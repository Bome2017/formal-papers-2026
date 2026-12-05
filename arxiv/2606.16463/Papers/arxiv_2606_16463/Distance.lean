module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "Geodesic Interpolation on
   the Grassmann Manifold: GLERP and Recursive GIDER Interpolants", arXiv:2606.16463,
   https://arxiv.org/abs/2606.16463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SubspaceAngle
public import Papers.arxiv_2606_16463.ExpLog
public import Papers.arxiv_2606_16463.PrincipalAngles

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing

/-!
# Geodesic Distance, Principal Angles, and Local Equivalence on $\mathrm{Gr}(r, m)$

This module formalizes the geodesic distance formula and metric equivalences from Sections 2.1
and 2.2 of Leung (`arXiv:2606.16463v1`) on the Grassmann manifold $\mathrm{Gr}(r, m)$:

1. **Geodesic distance in terms of principal angles**:
   `dist_eq_sqrt_sum_sq_principalAngles` proves
   $d_{\mathrm{Gr}}(\mathcal{X}, \mathcal{Y}) = \bigl(\sum_{j=0}^{r-1} \theta_j^2\bigr)^{1/2}$.
2. **Principal-angle and acute-angle distance criteria**: `principalAnglesVec_le_dist`,
   `maxPrincipalAngle_le_dist`, `forall_principalAnglesVec_lt_pi_div_two_of_dist_lt`.
3. **Global and local equivalence with chordal / projector-Frobenius distance**:
   `chordalDist_le_dist`, `dist_le_pi_div_two_mul_chordalDist`,
   `inv_sqrt_two_mul_frobenius_proj_sub_le_dist`, and
   `dist_le_pi_div_two_sqrt_two_mul_frobenius_proj_sub`.

## Main declarations

* `Papers.«arxiv-2606.16463».dist_eq_sqrt_sum_sq_principalAngles`:
  $d_{\mathrm{Gr}}(\mathcal{X}, \mathcal{Y}) = (\sum_j \theta_j^2)^{1/2}$.
* `Papers.«arxiv-2606.16463».principalAnglesVec_le_dist`,
  `Papers.«arxiv-2606.16463».maxPrincipalAngle_le_dist`,
  `Papers.«arxiv-2606.16463».forall_principalAnglesVec_lt_pi_div_two_of_dist_lt`: principal angle
  bounds from $d_{\mathrm{Gr}}$.
* `Papers.«arxiv-2606.16463».chordalDist_le_dist`,
  `Papers.«arxiv-2606.16463».dist_le_pi_div_two_mul_chordalDist`,
  `Papers.«arxiv-2606.16463».inv_sqrt_two_mul_frobenius_proj_sub_le_dist`,
  `Papers.«arxiv-2606.16463».dist_le_pi_div_two_sqrt_two_mul_frobenius_proj_sub`: equivalence of
  geodesic distance and projector-Frobenius / chordal distance.

## Source correspondence

* `leu26_NoFormat.tex` (`arXiv:2606.16463v1`):
  - Section 2.1 (`\label{sec:grassmann}`): $d_{\mathrm{Gr}}(\mathcal{Y}_0, \mathcal{Y}_1) =
    (\sum_{j=1}^r \theta_j^2)^{1/2}$, acute-angle condition $\theta_j < \pi / 2$, and equivalence
    with $\frac{1}{\sqrt{2}} \|P_0 - P_1\|_F$.
-/

public section

open Bundle Matrix Set TauCeti TauCeti.finiteGrassmannian TauCeti.Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Frobenius

noncomputable section

namespace Papers.arxiv_2606_16463

/-! ### 1. Geodesic Distance Upper and Lower Bounds via Principal Angles -/

private lemma eq_zero_of_mem_Icc_pi_div_two_sin_eq_zero {θ : ℝ}
    (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi / 2) (hsin : Real.sin θ = 0) : θ = 0 := by
  by_contra hne
  have hpos : 0 < θ := lt_of_le_of_ne h0 (Ne.symm hne)
  have hlt : θ < Real.pi := lt_of_le_of_lt hpi (by linarith [Real.pi_pos])
  exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne' hsin

private lemma dist_le_sqrt_sum_sq_principalAngles {r m : ℕ} (x y : Grassmannian r m) :
    dist x y ≤ Real.sqrt (∑ j : Fin r, principalAnglesVec x y j ^ 2) := by
  obtain ⟨Y₀, hY₀, rfl⟩ := exists_orthonormal_rep x
  obtain ⟨Y₁, hY₁, rfl⟩ := exists_orthonormal_rep y
  obtain ⟨A, B, hA, hB, hM⟩ :=
    exists_orthogonal_transpose_mul_eq_cos_principalAngles Y₀ Y₁ hY₀ hY₁
  set x₀ := TauCeti.finiteGrassmannian.ofOrthonormalCols Y₀ hY₀
  set y₀ := TauCeti.finiteGrassmannian.ofOrthonormalCols Y₁ hY₁
  let θ : Fin r → ℝ := principalAnglesVec x₀ y₀
  let Au : Matrix.unitaryGroup (Fin r) ℝ :=
    ⟨A, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      exact mul_eq_one_comm.mp hA⟩
  let Bu : Matrix.unitaryGroup (Fin r) ℝ :=
    ⟨B, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      exact mul_eq_one_comm.mp hB⟩
  let X₀ : Matrix (Fin m) (Fin r) ℝ := Y₀ * A
  let X₁ : Matrix (Fin m) (Fin r) ℝ := Y₁ * B
  have hX₀ : X₀ᵀ * X₀ = 1 := by
    calc X₀ᵀ * X₀ = Aᵀ * (Y₀ᵀ * Y₀) * A := by simp only [X₀, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hY₀, Matrix.mul_one, hA]
  have hX₁ : X₁ᵀ * X₁ = 1 := by
    calc X₁ᵀ * X₁ = Bᵀ * (Y₁ᵀ * Y₁) * B := by simp only [X₁, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hY₁, Matrix.mul_one, hB]
  have hX₀X₁ : X₀ᵀ * X₁ = Matrix.diagonal (fun j ↦ Real.cos (θ j)) := by
    calc X₀ᵀ * X₁ = Aᵀ * (Y₀ᵀ * Y₁) * B := by
          simp only [X₀, X₁, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Aᵀ * (A * Matrix.diagonal (fun j ↦ Real.cos (θ j)) * Bᵀ) * B := by rw [hM]
      _ = (Aᵀ * A) * Matrix.diagonal (fun j ↦ Real.cos (θ j)) * (Bᵀ * B) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j ↦ Real.cos (θ j)) := by
            rw [hA, hB, Matrix.one_mul, Matrix.mul_one]
  let W : Matrix (Fin m) (Fin r) ℝ := X₁ - X₀ * Matrix.diagonal (fun j ↦ Real.cos (θ j))
  have hX₀W : X₀ᵀ * W = 0 := by
    dsimp only [W]
    rw [Matrix.mul_sub, hX₀X₁, ← Matrix.mul_assoc, hX₀, Matrix.one_mul, sub_self]
  have hWX₀ : Wᵀ * X₀ = 0 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hX₀W
  have hWTW : Wᵀ * W = Matrix.diagonal (fun j ↦ Real.sin (θ j) ^ 2) := by
    dsimp only [W]
    have hX₁X₀ : X₁ᵀ * X₀ = Matrix.diagonal (fun j ↦ Real.cos (θ j)) := by
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hX₀X₁
    calc (X₁ - X₀ * Matrix.diagonal (fun j ↦ Real.cos (θ j)))ᵀ *
          (X₁ - X₀ * Matrix.diagonal (fun j ↦ Real.cos (θ j)))
        = X₁ᵀ * X₁ - X₁ᵀ * X₀ * Matrix.diagonal (fun j ↦ Real.cos (θ j)) -
            Matrix.diagonal (fun j ↦ Real.cos (θ j)) * (X₀ᵀ * X₁) +
            Matrix.diagonal (fun j ↦ Real.cos (θ j)) * (X₀ᵀ * X₀) *
              Matrix.diagonal (fun j ↦ Real.cos (θ j)) := by
            simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.diagonal_transpose,
              Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
            abel
      _ = 1 - Matrix.diagonal (fun j ↦ Real.cos (θ j) ^ 2) := by
            rw [hX₁, hX₁X₀, hX₀X₁, hX₀, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            ext i j
            by_cases hij : i = j <;> simp [hij, sq]
      _ = Matrix.diagonal (fun j ↦ Real.sin (θ j) ^ 2) := by
            ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
              linarith [Real.sin_sq_add_cos_sq (θ i)]
            · simp [hij]
  let cfun (t : ℝ) (j : Fin r) : ℝ := Real.cos (t * θ j)
  let sfun (t : ℝ) (j : Fin r) : ℝ :=
    if Real.sin (θ j) = 0 then 0 else Real.sin (t * θ j) / Real.sin (θ j)
  let Z : ℝ → Matrix (Fin m) (Fin r) ℝ :=
    fun t ↦ X₀ * Matrix.diagonal (cfun t) + W * Matrix.diagonal (sfun t)
  have hZ : ∀ t : ℝ, (Z t)ᵀ * Z t = 1 := fun t ↦ by
    calc (Z t)ᵀ * Z t
        = Matrix.diagonal (cfun t) * (X₀ᵀ * X₀) * Matrix.diagonal (cfun t) +
            Matrix.diagonal (cfun t) * (X₀ᵀ * W) * Matrix.diagonal (sfun t) +
            Matrix.diagonal (sfun t) * (Wᵀ * X₀) * Matrix.diagonal (cfun t) +
            Matrix.diagonal (sfun t) * (Wᵀ * W) * Matrix.diagonal (sfun t) := by
          simp only [Z, Matrix.transpose_add, Matrix.transpose_mul, Matrix.diagonal_transpose,
            Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
          abel
      _ = Matrix.diagonal (fun j ↦ cfun t j ^ 2 + sfun t j ^ 2 * Real.sin (θ j) ^ 2) := by
          rw [hX₀, hX₀W, hWX₀, hWTW, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
            Matrix.mul_zero, Matrix.zero_mul, add_zero, add_zero,
            Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
            Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij; simp [sq]; ring
          · simp [hij]
      _ = 1 := by
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, cfun, sfun]
            by_cases hs : Real.sin (θ i) = 0
            · have hθ0 : θ i = 0 := eq_zero_of_mem_Icc_pi_div_two_sin_eq_zero
                (principalAnglesVec_nonneg x₀ y₀ i) (principalAnglesVec_le_pi_div_two x₀ y₀ i) hs
              simp [hθ0]
            · simp only [hs, ↓reduceIte]
              have hdiv : (Real.sin (t * θ i) / Real.sin (θ i)) ^ 2 * Real.sin (θ i) ^ 2 =
                  Real.sin (t * θ i) ^ 2 := by
                field_simp [hs]
              rw [hdiv, Real.cos_sq_add_sin_sq]
          · simp [hij]
  have hZ0 : Z 0 = X₀ := by
    have hc0 : Matrix.diagonal (cfun 0) = 1 := by
      ext i j; by_cases hij : i = j <;> simp [cfun, hij, Matrix.one_apply]
    have hs0 : Matrix.diagonal (sfun 0) = 0 := by
      ext i j; by_cases hij : i = j <;> simp [sfun, hij]
    dsimp only [Z]
    rw [hc0, hs0, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have hW_col_zero : ∀ j : Fin r, Real.sin (θ j) = 0 → ∀ i : Fin m, W i j = 0 := by
    intro j hs i
    have hdiag := congrFun (congrFun hWTW j) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq, hs,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hdiag
    have hsq : W i j * W i j = 0 := by
      have := Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ mul_self_nonneg (W k j)) |>.1
        hdiag i (Finset.mem_univ i)
      exact this
    exact mul_self_eq_zero.1 hsq
  have hZ1 : Z 1 = X₁ := by
    have hWs : W * Matrix.diagonal (sfun 1) = W := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sfun, one_mul]
      split_ifs with hs
      · simp [hW_col_zero j hs i]
      · simp [div_self hs]
    dsimp only [Z]
    rw [hWs]
    have hXc : Matrix.diagonal (cfun 1) = Matrix.diagonal (fun j ↦ Real.cos (θ j)) := by
      ext i j; simp [cfun]
    rw [hXc]
    dsimp only [W]
    abel
  let γ : ℝ → Grassmannian r m := fun t ↦ TauCeti.finiteGrassmannian.ofOrthonormalCols (Z t) (hZ t)
  have hγ0 : γ 0 = x₀ := by
    dsimp only [γ]
    have hx₀' : TauCeti.finiteGrassmannian.ofOrthonormalCols X₀ (by simpa using hX₀) = x₀ :=
      TauCeti.finiteGrassmannian.ofOrthonormalCols_mul_unitary (by simpa using hY₀) Au
    calc TauCeti.finiteGrassmannian.ofOrthonormalCols (Z 0) (hZ 0)
        = TauCeti.finiteGrassmannian.ofOrthonormalCols X₀ (by simpa using hX₀) := by
          congr 1
      _ = x₀ := hx₀'
  have hγ1 : γ 1 = y₀ := by
    dsimp only [γ]
    have hy₀' : TauCeti.finiteGrassmannian.ofOrthonormalCols X₁ (by simpa using hX₁) = y₀ :=
      TauCeti.finiteGrassmannian.ofOrthonormalCols_mul_unitary (by simpa using hY₁) Bu
    calc TauCeti.finiteGrassmannian.ofOrthonormalCols (Z 1) (hZ 1)
        = TauCeti.finiteGrassmannian.ofOrthonormalCols X₁ (by simpa using hX₁) := by
          congr 1
      _ = y₀ := hy₀'
  have hZ_smooth : ∀ i j, ContDiff ℝ ∞ fun t ↦ Z t i j := fun i j ↦ by
    have hfun : (fun t ↦ Z t i j) = fun t ↦
        X₀ i j * Real.cos (t * θ j) + W i j * sfun t j := funext fun t ↦ by
      simp only [Z, Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, cfun]
    rw [hfun]
    refine (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_id.mul contDiff_const))).add ?_
    by_cases hs : Real.sin (θ j) = 0
    · simp only [sfun, hs, ↓reduceIte]
      exact contDiff_const
    · simp only [sfun, hs, ↓reduceIte]
      exact contDiff_const.mul ((Real.contDiff_sin.comp
        (contDiff_id.mul contDiff_const)).div_const _)
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) (GrassmannModel r m) ∞ γ :=
    contMDiff_ofOrthonormalCols Z hZ hZ_smooth
  let cfun' (t : ℝ) (j : Fin r) : ℝ := -(θ j * Real.sin (t * θ j))
  let sfun' (t : ℝ) (j : Fin r) : ℝ :=
    if Real.sin (θ j) = 0 then 0 else θ j * Real.cos (t * θ j) / Real.sin (θ j)
  let Z' (t : ℝ) : Matrix (Fin m) (Fin r) ℝ :=
    X₀ * Matrix.diagonal (cfun' t) + W * Matrix.diagonal (sfun' t)
  have hderiv_Z : ∀ t : ℝ, deriv Z t = Z' t := fun t ↦ by
    let Eij (i : Fin m) (j : Fin r) : Matrix (Fin m) (Fin r) ℝ :=
      Matrix.of fun a b ↦ if a = i ∧ b = j then 1 else 0
    have hdecomp : ∀ M : Matrix (Fin m) (Fin r) ℝ,
        M = ∑ i : Fin m, ∑ j : Fin r, M i j • Eij i j := fun M ↦ by
      ext a b
      simp [Eij, Matrix.sum_apply, ite_and]
    have hZ_entry : ∀ i j, HasDerivAt (fun s : ℝ ↦ Z s i j) (Z' t i j) t := fun i j ↦ by
      have hfun : (fun s : ℝ ↦ Z s i j) = fun s ↦
          X₀ i j * Real.cos (s * θ j) + W i j * sfun s j := funext fun s ↦ by
        simp only [Z, Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, cfun]
      have hZ'_ij : Z' t i j = X₀ i j * cfun' t j + W i j * sfun' t j := by
        simp only [Z', Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hfun, hZ'_ij]
      have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (s * θ j)) (cfun' t j) t := by
        exact (((hasDerivAt_id' t).mul_const (θ j)).cos).congr_deriv (by
          simp only [cfun']; ring)
      have hsin : HasDerivAt (fun s : ℝ ↦ sfun s j) (sfun' t j) t := by
        by_cases hs : Real.sin (θ j) = 0
        · simp only [sfun, sfun', hs, ↓reduceIte]
          exact hasDerivAt_const t (0 : ℝ)
        · simp only [sfun, sfun', hs, ↓reduceIte]
          exact ((((hasDerivAt_id' t).mul_const (θ j)).sin).div_const _).congr_deriv (by
            simp only [one_mul]; ring)
      exact (hcos.const_mul (X₀ i j)).add (hsin.const_mul (W i j))
    have hZ_has : HasDerivAt Z (Z' t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ ∑ i : Fin m, ∑ j : Fin r, Z s i j • Eij i j)
          (∑ i : Fin m, ∑ j : Fin r, Z' t i j • Eij i j) t :=
        HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
          (hZ_entry i j).smul_const (Eij i j)
      simpa only [← hdecomp] using h1
    exact hZ_has.deriv
  have hZ_orth_Z' : ∀ t : ℝ, (Z t)ᵀ * Z' t = 0 := fun t ↦ by
    calc (Z t)ᵀ * Z' t
        = Matrix.diagonal (cfun t) * (X₀ᵀ * X₀) * Matrix.diagonal (cfun' t) +
            Matrix.diagonal (cfun t) * (X₀ᵀ * W) * Matrix.diagonal (sfun' t) +
            Matrix.diagonal (sfun t) * (Wᵀ * X₀) * Matrix.diagonal (cfun' t) +
            Matrix.diagonal (sfun t) * (Wᵀ * W) * Matrix.diagonal (sfun' t) := by
          simp only [Z, Z', Matrix.transpose_add, Matrix.transpose_mul, Matrix.diagonal_transpose,
            Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
          abel
      _ = Matrix.diagonal (fun j ↦ cfun t j * cfun' t j +
            sfun t j * Real.sin (θ j) ^ 2 * sfun' t j) := by
          rw [hX₀, hX₀W, hWX₀, hWTW, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
            Matrix.mul_zero, Matrix.zero_mul, add_zero, add_zero,
            Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
            Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
      _ = 0 := by
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, cfun, cfun', sfun, sfun']
            by_cases hs : Real.sin (θ i) = 0
            · have hθ0 : θ i = 0 := eq_zero_of_mem_Icc_pi_div_two_sin_eq_zero
                (principalAnglesVec_nonneg x₀ y₀ i) (principalAnglesVec_le_pi_div_two x₀ y₀ i) hs
              simp [hθ0]
            · simp only [hs, ↓reduceIte]
              field_simp [hs]
              ring
          · simp [hij]
  have hZ'TZ' : ∀ t : ℝ, (Z' t)ᵀ * Z' t = Matrix.diagonal (fun j ↦ θ j ^ 2) := fun t ↦ by
    calc (Z' t)ᵀ * Z' t
        = Matrix.diagonal (cfun' t) * (X₀ᵀ * X₀) * Matrix.diagonal (cfun' t) +
            Matrix.diagonal (cfun' t) * (X₀ᵀ * W) * Matrix.diagonal (sfun' t) +
            Matrix.diagonal (sfun' t) * (Wᵀ * X₀) * Matrix.diagonal (cfun' t) +
            Matrix.diagonal (sfun' t) * (Wᵀ * W) * Matrix.diagonal (sfun' t) := by
          simp only [Z', Matrix.transpose_add, Matrix.transpose_mul, Matrix.diagonal_transpose,
            Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
          abel
      _ = Matrix.diagonal (fun j ↦ cfun' t j ^ 2 + sfun' t j ^ 2 * Real.sin (θ j) ^ 2) := by
          rw [hX₀, hX₀W, hWX₀, hWTW, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
            Matrix.mul_zero, Matrix.zero_mul, add_zero, add_zero,
            Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
            Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij; simp [sq]; ring
          · simp [hij]
      _ = Matrix.diagonal (fun j ↦ θ j ^ 2) := by
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, cfun', sfun']
            by_cases hs : Real.sin (θ i) = 0
            · have hθ0 : θ i = 0 := eq_zero_of_mem_Icc_pi_div_two_sin_eq_zero
                (principalAnglesVec_nonneg x₀ y₀ i) (principalAnglesVec_le_pi_div_two x₀ y₀ i) hs
              simp [hθ0]
            · simp only [hs, ↓reduceIte]
              have hdiv : (θ i * Real.cos (t * θ i) / Real.sin (θ i)) ^ 2 * Real.sin (θ i) ^ 2 =
                  θ i ^ 2 * Real.cos (t * θ i) ^ 2 := by
                field_simp [hs]
              rw [neg_sq, hdiv]
              linear_combination θ i ^ 2 * Real.sin_sq_add_cos_sq (t * θ i)
          · simp [hij]
  set L : ℝ := Real.sqrt (∑ j : Fin r, θ j ^ 2)
  have hnorm_vel : ∀ t : ℝ, ‖TauCeti.Manifold.curveVelocity (GrassmannModel r m) γ t‖ ≤ L := by
    intro t
    have hiso := (tangentSpaceEquiv (Z t) (hZ t)).norm_map
      (TauCeti.Manifold.curveVelocity (GrassmannModel r m) γ t)
    rw [← hiso, HorizontalTangent.norm_eq_frobenius,
      tangentSpaceEquiv_curveVelocity Z hZ hZ_smooth t, hderiv_Z t, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_assoc, hZ_orth_Z' t, Matrix.mul_zero, sub_zero]
    have hsq : ‖Z' t‖ ^ 2 = ∑ j : Fin r, θ j ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      have htr : ∑ i : Fin m, ∑ j : Fin r, Z' t i j * Z' t i j = ((Z' t)ᵀ * Z' t).trace := by
        rw [Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_comm
      rw [htr, hZ'TZ' t, Matrix.trace_diagonal]
    exact Real.le_sqrt_of_sq_le hsq.le
  let K : NNReal := ⟨L, Real.sqrt_nonneg _⟩
  have hLip : LipschitzOnWith K γ (Set.Icc (0 : ℝ) 1) :=
    TauCeti.IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le
      ordConnected_Icc (fun t _ ↦ (hγ_smooth.of_le (WithTop.coe_le_coe.2 le_top)) t)
      (fun t _ ↦ hnorm_vel t)
  have hdist := hLip.dist_le_mul (0 : ℝ) (by simp) (1 : ℝ) (by simp)
  rw [hγ0, hγ1] at hdist
  change dist x₀ y₀ ≤ L * dist (0 : ℝ) 1 at hdist
  simpa [Real.dist_eq] using hdist

private lemma le_abs_of_abs_cos_eq_cos {θ s : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi / 2)
    (hcos : |Real.cos s| = Real.cos θ) : θ ≤ |s| := by
  by_cases hs : Real.pi / 2 ≤ |s|
  · exact hpi.trans hs
  · push Not at hs
    have hpos_mem : |s| ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨abs_nonneg s, hs.le.trans (by linarith [Real.pi_pos])⟩
    have hθ_mem : θ ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨h0, hpi.trans (by linarith [Real.pi_pos])⟩
    have hcos_abs_pos : 0 ≤ Real.cos |s| :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, abs_nonneg s], hs.le⟩
    have hcos_eq : Real.cos |s| = Real.cos θ := by
      calc Real.cos |s| = abs (Real.cos |s|) := (abs_of_nonneg hcos_abs_pos).symm
        _ = abs (Real.cos s) := by rw [Real.cos_abs]
        _ = Real.cos θ := hcos
    exact (Real.strictAntiOn_cos.injOn hpos_mem hθ_mem hcos_eq).ge

private lemma singularValues_transpose_mul_eq_cos_principalAngles {r m : ℕ}
    (X Y : Matrix (Fin m) (Fin r) ℝ) (hX : Xᵀ * X = 1) (hY : Yᵀ * Y = 1) (k : Fin r) :
    (Xᵀ * Y).toEuclideanLin.singularValues k =
      Real.cos (principalAnglesVec
        (TauCeti.finiteGrassmannian.ofOrthonormalCols X hX)
        (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY) k.rev) := by
  let D := (Matrix.canonicalThinSVD (Xᵀ * Y)).castRank (min_self r)
  have hD_ord : (D.castRank (min_self r).symm).IsOrderedThinSVD (Xᵀ * Y) := by
    have heq : D.castRank (min_self r).symm = Matrix.canonicalThinSVD (Xᵀ * Y) := by
      ext i j <;> simp [D, Matrix.CompactSVD.castRank_U, Matrix.CompactSVD.castRank_s,
        Matrix.CompactSVD.castRank_V]
    rw [heq]
    exact Matrix.isOrderedThinSVD_canonicalThinSVD (Xᵀ * Y)
  have h1 := hD_ord.singularValues_eq (Fin.cast (min_self r).symm k)
  have hcast : Fin.cast (min_self r) (Fin.cast (min_self r).symm k) = k := by ext; rfl
  have h2 : D.s k = (Xᵀ * Y).toEuclideanLin.singularValues k := by
    simpa only [Matrix.CompactSVD.castRank_s, Function.comp_apply, hcast, Fin.val_cast] using h1
  rw [← h2]
  exact svd_transpose_mul_singularValues_eq_cos_principalAngles X Y hX hY D hD_ord k

private lemma sqrt_sum_sq_principalAngles_le_dist {r m : ℕ} (x y : Grassmannian r m) :
    Real.sqrt (∑ j : Fin r, principalAnglesVec x y j ^ 2) ≤ dist x y := by
  obtain ⟨Y₀, hY₀, rfl⟩ := exists_orthonormal_rep x
  set x₀ := TauCeti.finiteGrassmannian.ofOrthonormalCols Y₀ hY₀
  obtain ⟨v, hv_exp, hv_norm⟩ := TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist
    (expDomain_grassmannian_eq_univ x₀) y
  let Δ := tangentSpaceEquiv Y₀ hY₀ v
  have hrm : r ≤ m := rank_le_of_orthonormalCols hY₀
  let D := (Matrix.canonicalThinSVD Δ.val).castRank (Nat.min_eq_right hrm)
  have hD : D.IsCompactSVD Δ.val :=
    (Matrix.isOrderedThinSVD_canonicalThinSVD Δ.val).1.castRank (Nat.min_eq_right hrm)
  obtain ⟨hU, hV, _, heval⟩ := (Matrix.CompactSVD.isCompactSVD_iff D Δ.val).1 hD
  let Vu : Matrix.unitaryGroup (Fin r) ℝ :=
    ⟨D.V, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      exact mul_eq_one_comm.mp hV⟩
  let X₀ := Y₀ * D.V
  have hX₀ : X₀ᵀ * X₀ = 1 := by
    calc X₀ᵀ * X₀ = D.Vᵀ * (Y₀ᵀ * Y₀) * D.V := by
          simp only [X₀, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hY₀, Matrix.mul_one, hV]
  let Y₂ := Y₀ * D.V * Matrix.diagonal (fun i ↦ Real.cos (D.s i)) +
    D.U * Matrix.diagonal (fun i ↦ Real.sin (D.s i))
  have hY₀U_sin : Y₀ᵀ * (D.U * Matrix.diagonal (fun i ↦ Real.sin (D.s i))) = 0 := by
    have hY₀Δ : Y₀ᵀ * Δ.val = 0 := Δ.orth
    have hY₀UD : Y₀ᵀ * D.U * Matrix.diagonal D.s = 0 := by
      calc Y₀ᵀ * D.U * Matrix.diagonal D.s
          = (Y₀ᵀ * (D.U * Matrix.diagonal D.s * D.Vᵀ)) * D.V := by
            simp only [Matrix.mul_assoc, hV, Matrix.mul_one]
        _ = (Y₀ᵀ * D.eval) * D.V := rfl
        _ = (Y₀ᵀ * Δ.val) * D.V := by rw [← heval]
        _ = 0 := by rw [hY₀Δ, Matrix.zero_mul]
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.zero_apply]
    by_cases hs : D.s j = 0
    · simp [hs]
    · have hij := congrFun (congrFun hY₀UD i) j
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.zero_apply] at hij
      have hdot : (∑ k : Fin m, Y₀ k i * D.U k j) = 0 := by
        have hdot' : (∑ k : Fin m, Y₀ᵀ i k * D.U k j) * D.s j = 0 := by simpa using hij
        exact (mul_eq_zero.1 hdot').resolve_right hs
      have hdot'' : (∑ k : Fin m, Y₀ᵀ i k * D.U k j) = 0 := by simpa using hdot
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, hdot'', zero_mul]
  have hU_sin_Y₀ : (D.U * Matrix.diagonal (fun i ↦ Real.sin (D.s i)))ᵀ * Y₀ = 0 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hY₀U_sin
  have hY₂_orth : Y₂ᵀ * Y₂ = 1 := by
    let Dc := Matrix.diagonal (fun i ↦ Real.cos (D.s i))
    let Ds := Matrix.diagonal (fun i ↦ Real.sin (D.s i))
    calc Y₂ᵀ * Y₂ = Dc * (D.Vᵀ * (Y₀ᵀ * Y₀) * D.V) * Dc +
          Dc * D.Vᵀ * (Y₀ᵀ * (D.U * Ds)) +
          ((D.U * Ds)ᵀ * Y₀) * D.V * Dc +
          Ds * (D.Uᵀ * D.U) * Ds := by
            simp only [Y₂, Dc, Ds, Matrix.transpose_add, Matrix.transpose_mul,
              Matrix.diagonal_transpose, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
            abel
      _ = Dc * Dc + Ds * Ds := by
            rw [hY₀, Matrix.mul_one, hV, Matrix.mul_one, hY₀U_sin, hU_sin_Y₀, hU, Matrix.mul_one,
              Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, add_zero, add_zero]
      _ = 1 := by
            dsimp only [Dc, Ds]
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← sq,
                Real.cos_sq_add_sin_sq]
            · simp [hij]
  have hy_eq : y = TauCeti.finiteGrassmannian.ofOrthonormalCols Y₂ (by simpa using hY₂_orth) := by
    rw [← hv_exp, ← grassmannExp_eq_riemannianExp]
    exact (grassmannExp_ofOrthonormalCols Y₀ hY₀ v D hD).2.2
  have hx₀_eq : x₀ = TauCeti.finiteGrassmannian.ofOrthonormalCols X₀ (by simpa using hX₀) :=
    (TauCeti.finiteGrassmannian.ofOrthonormalCols_mul_unitary (by simpa using hY₀) Vu).symm
  have hX₀Y₂ : X₀ᵀ * Y₂ = Matrix.diagonal (fun i ↦ Real.cos (D.s i)) := by
    calc X₀ᵀ * Y₂ = D.Vᵀ * (Y₀ᵀ * Y₀) * D.V * Matrix.diagonal (fun i ↦ Real.cos (D.s i)) +
          D.Vᵀ * (Y₀ᵀ * (D.U * Matrix.diagonal (fun i ↦ Real.sin (D.s i)))) := by
            simp only [X₀, Y₂, Matrix.transpose_mul, Matrix.mul_add, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ Real.cos (D.s i)) := by
            rw [hY₀, Matrix.mul_one, hV, Matrix.one_mul, hY₀U_sin, Matrix.mul_zero, add_zero]
  set θ := principalAnglesVec x₀ y
  let perm : Equiv.Perm (Fin r) := Tuple.sortDesc (fun i : Fin r ↦ Real.cos (D.s i) ^ 2)
  have hμ_anti : Antitone fun k : Fin r ↦ Real.cos (D.s (perm k)) ^ 2 :=
    fun _ _ hab ↦ Tuple.antitone_sortDesc (fun i : Fin r ↦ Real.cos (D.s i) ^ 2) hab
  let e₀ : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)) :=
    EuclideanSpace.basisFun (Fin r) ℝ
  let e : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)) := e₀.reindex perm.symm
  let M : Matrix (Fin r) (Fin r) ℝ := X₀ᵀ * Y₂
  have hMe : ∀ k : Fin r, (LinearMap.adjoint M.toEuclideanLin ∘ₗ M.toEuclideanLin) (e k) =
      (Real.cos (D.s (perm k)) ^ 2) • e k := fun k ↦ by
    have hek : e k = e₀ (perm k) := by simp [e]
    rw [hek]
    apply ext_inner_right ℝ
    intro w
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
    have hdiag_apply : ∀ (d : Fin r → ℝ) (z : EuclideanSpace ℝ (Fin r)) (a : Fin r),
        ((Matrix.diagonal d).toEuclideanLin z).ofLp a = d a * z.ofLp a := fun d z a ↦ by
      change (Matrix.diagonal d *ᵥ z.ofLp) a = d a * z.ofLp a
      rw [Matrix.mulVec_diagonal]
    have hsingle : ∀ (i a : Fin r), (e₀ i).ofLp a = if a = i then (1 : ℝ) else 0 := fun i a ↦ by
      simp only [e₀, EuclideanSpace.basisFun_apply]
      change (Pi.single i (1 : ℝ) : Fin r → ℝ) a = _
      rw [Pi.single_apply]
    simp only [M, hX₀Y₂, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hdiag_apply,
      PiLp.smul_apply, smul_eq_mul, hsingle, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hsq_sv : ∀ k : Fin r, M.toEuclideanLin.singularValues k ^ 2 =
      Real.cos (D.s (perm k)) ^ 2 := fun k ↦
    LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      M.toEuclideanLin e hμ_anti hMe k
  have hsv_eq : ∀ k : Fin r, M.toEuclideanLin.singularValues k = Real.cos (θ k.rev) := fun k ↦ by
    have h := singularValues_transpose_mul_eq_cos_principalAngles X₀ Y₂ hX₀ hY₂_orth k
    have hθ_eq : principalAnglesVec
        (TauCeti.finiteGrassmannian.ofOrthonormalCols X₀ hX₀)
        (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₂ hY₂_orth) = θ := by
      rw [← hx₀_eq, ← hy_eq]
    dsimp only [M]
    rw [← hθ_eq]
    exact h
  have hθ_le : ∀ k : Fin r, θ k.rev ^ 2 ≤ D.s (perm k) ^ 2 := fun k ↦ by
    have hcos_sq : Real.cos (θ k.rev) ^ 2 = Real.cos (D.s (perm k)) ^ 2 := by
      rw [← hsv_eq k, hsq_sv k]
    have hcos_nonneg : 0 ≤ Real.cos (θ k.rev) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [principalAnglesVec_nonneg x₀ y k.rev, Real.pi_pos],
          principalAnglesVec_le_pi_div_two x₀ y k.rev⟩
    have hcos_abs : |Real.cos (D.s (perm k))| = Real.cos (θ k.rev) := by
      have := (sq_eq_sq₀ (abs_nonneg _) hcos_nonneg).1 (by simpa [sq_abs] using hcos_sq.symm)
      exact this
    have hle := le_abs_of_abs_cos_eq_cos (principalAnglesVec_nonneg x₀ y k.rev)
      (principalAnglesVec_le_pi_div_two x₀ y k.rev) hcos_abs
    have hsq : θ k.rev ^ 2 ≤ |D.s (perm k)| ^ 2 :=
      (sq_le_sq₀ (principalAnglesVec_nonneg x₀ y k.rev) (abs_nonneg _)).2 hle
    rwa [sq_abs] at hsq
  have hsum_le : (∑ j : Fin r, θ j ^ 2) ≤ ∑ k : Fin r, D.s k ^ 2 := by
    calc (∑ j : Fin r, θ j ^ 2) = ∑ k : Fin r, θ k.rev ^ 2 := by
          rw [← Equiv.sum_comp Fin.revPerm]
          rfl
      _ ≤ ∑ k : Fin r, D.s (perm k) ^ 2 := Finset.sum_le_sum fun k _ ↦ hθ_le k
      _ = ∑ k : Fin r, D.s k ^ 2 := Equiv.sum_comp perm (fun k ↦ D.s k ^ 2)
  have hnorm_sq : ‖v‖ ^ 2 = ∑ k : Fin r, D.s k ^ 2 := by
    have hiso := (tangentSpaceEquiv Y₀ hY₀).norm_map v
    rw [← hiso, HorizontalTangent.norm_eq_frobenius, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [← sq]
    exact (Matrix.CompactSVD.IsCompactSVD.sum_sq_eq_sum_sq_entries hD).symm
  rw [← hv_norm]
  exact Real.sqrt_le_iff.2 ⟨norm_nonneg v, by linarith⟩

/-- **Grassmann geodesic distance formula**:
$d_{\mathrm{Gr}}(\mathcal{X}, \mathcal{Y}) = \bigl(\sum_{j=0}^{r-1} \theta_j(\mathcal{X},
\mathcal{Y})^2\bigr)^{1/2}$. -/
theorem dist_eq_sqrt_sum_sq_principalAngles {r m : ℕ} (x y : Grassmannian r m) :
    dist x y = Real.sqrt (∑ j : Fin r, principalAnglesVec x y j ^ 2) :=
  le_antisymm (dist_le_sqrt_sum_sq_principalAngles x y)
    (sqrt_sum_sq_principalAngles_le_dist x y)

/-! ### 2. Principal-Angle Bounds and Equivalence with Projector / Chordal Distance -/

/-- Each individual principal angle is bounded above by the Grassmann geodesic distance:
$\theta_j(\mathcal{X}, \mathcal{Y}) \le d_{\mathrm{Gr}}(\mathcal{X}, \mathcal{Y})$. -/
theorem principalAnglesVec_le_dist {r m : ℕ} (x y : Grassmannian r m) (j : Fin r) :
    principalAnglesVec x y j ≤ dist x y := by
  rw [dist_eq_sqrt_sum_sq_principalAngles]
  have hsq : principalAnglesVec x y j ^ 2 ≤ ∑ k : Fin r, principalAnglesVec x y k ^ 2 :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (principalAnglesVec x y k)) (Finset.mem_univ j)
  exact (Real.sqrt_sq (principalAnglesVec_nonneg x y j)).symm.trans_le (Real.sqrt_le_sqrt hsq)

/-- The largest principal angle is bounded above by the Grassmann geodesic distance:
$\theta_{\max}(\mathcal{X}, \mathcal{Y}) \le d_{\mathrm{Gr}}(\mathcal{X}, \mathcal{Y})$. -/
theorem maxPrincipalAngle_le_dist {r m : ℕ} (x y : Grassmannian r m) :
    x.toEuclidean.maxPrincipalAngle y.toEuclidean ≤ dist x y := by
  by_cases hr : r = 0
  · subst hr
    have h0 : x.toEuclidean = ⊥ :=
      Submodule.finrank_eq_zero.1 (finrank_toEuclidean x)
    have h1 : y.toEuclidean = ⊥ :=
      Submodule.finrank_eq_zero.1 (finrank_toEuclidean y)
    rw [h0, h1, Submodule.maxPrincipalAngle_self]
    exact dist_nonneg
  · have hpos : 0 < r := Nat.pos_of_ne_zero hr
    rw [Submodule.maxPrincipalAngle_eq_principalAngles_zero x.toEuclidean y.toEuclidean
      ((finrank_toEuclidean x).trans (finrank_toEuclidean y).symm)]
    simpa [principalAnglesVec_apply] using principalAnglesVec_le_dist x y ⟨0, hpos⟩

/-- If $d_{\mathrm{Gr}}(\mathcal{X}, \mathcal{Y}) < \pi / 2$, all principal angles are strictly
smaller than $\pi / 2$. -/
theorem forall_principalAnglesVec_lt_pi_div_two_of_dist_lt {r m : ℕ} {x y : Grassmannian r m}
    (h : dist x y < Real.pi / 2) (j : Fin r) :
    principalAnglesVec x y j < Real.pi / 2 :=
  lt_of_le_of_lt (principalAnglesVec_le_dist x y j) h

/-- Global comparison between chordal distance and Grassmann geodesic distance:
$\mathrm{chordalDist}(\mathcal{X}, \mathcal{Y}) \le d_{\mathrm{Gr}}(\mathcal{X}, \mathcal{Y})$. -/
theorem chordalDist_le_dist {r m : ℕ} (x y : Grassmannian r m) :
    TauCeti.finiteGrassmannian.chordalDist x y ≤ dist x y := by
  rw [chordalDist_eq_sqrt_sum_sq_sin_principalAnglesVec, dist_eq_sqrt_sum_sq_principalAngles]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
  exact Real.sin_sq_le_sq

/-- Upper bound for Grassmann geodesic distance by chordal distance:
$d_{\mathrm{Gr}}(\mathcal{X}, \mathcal{Y}) \le \frac{\pi}{2}\,\mathrm{chordalDist}(\mathcal{X},
\mathcal{Y})$. -/
theorem dist_le_pi_div_two_mul_chordalDist {r m : ℕ} (x y : Grassmannian r m) :
    dist x y ≤ (Real.pi / 2) * TauCeti.finiteGrassmannian.chordalDist x y := by
  rw [dist_eq_sqrt_sum_sq_principalAngles, chordalDist_eq_sqrt_sum_sq_sin_principalAnglesVec]
  have hpi : 0 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  rw [← Real.sqrt_sq hpi, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
  have h0 : 0 ≤ principalAnglesVec x y j := principalAnglesVec_nonneg x y j
  have hle : principalAnglesVec x y j ≤ Real.pi / 2 := principalAnglesVec_le_pi_div_two x y j
  have hmul : principalAnglesVec x y j ≤
      (Real.pi / 2) * Real.sin (principalAnglesVec x y j) := by
    have h := Real.mul_le_sin h0 hle
    calc principalAnglesVec x y j
        = (Real.pi / 2) * (2 / Real.pi * principalAnglesVec x y j) := by
          field_simp [Real.pi_ne_zero]
      _ ≤ (Real.pi / 2) * Real.sin (principalAnglesVec x y j) :=
          mul_le_mul_of_nonneg_left h hpi
  have hs0 : 0 ≤ (Real.pi / 2) * Real.sin (principalAnglesVec x y j) :=
    mul_nonneg hpi (Real.sin_nonneg_of_nonneg_of_le_pi h0 (hle.trans (by linarith [Real.pi_pos])))
  have hsq := sq_le_sq' (by linarith) hmul
  simpa [mul_pow] using hsq

/-- Global lower bound on Grassmann geodesic distance by scaled Frobenius projector distance:
$\frac{1}{\sqrt{2}} \|P_{\mathcal{X}} - P_{\mathcal{Y}}\|_F \le
d_{\mathrm{Gr}}(\mathcal{X}, \mathcal{Y})$. -/
theorem inv_sqrt_two_mul_frobenius_proj_sub_le_dist {r m : ℕ} (x y : Grassmannian r m) :
    (1 / √2 : ℝ) * ‖projMatrix x - projMatrix y‖ ≤ dist x y := by
  rw [inv_sqrt_two_mul_frobenius_proj_sub_eq_chordalDist]
  exact chordalDist_le_dist x y

/-- Global upper bound on Grassmann geodesic distance by Frobenius projector distance:
$d_{\mathrm{Gr}}(\mathcal{X}, \mathcal{Y}) \le \frac{\pi}{2 \sqrt{2}}
\|P_{\mathcal{X}} - P_{\mathcal{Y}}\|_F$. -/
theorem dist_le_pi_div_two_sqrt_two_mul_frobenius_proj_sub {r m : ℕ} (x y : Grassmannian r m) :
    dist x y ≤ (Real.pi / (2 * √2)) * ‖projMatrix x - projMatrix y‖ := by
  have h := dist_le_pi_div_two_mul_chordalDist x y
  rw [← inv_sqrt_two_mul_frobenius_proj_sub_eq_chordalDist] at h
  have heq : (Real.pi / 2) * ((1 / √2 : ℝ) * ‖projMatrix x - projMatrix y‖) =
      (Real.pi / (2 * √2)) * ‖projMatrix x - projMatrix y‖ := by
    ring
  exact h.trans_eq heq

end Papers.arxiv_2606_16463
