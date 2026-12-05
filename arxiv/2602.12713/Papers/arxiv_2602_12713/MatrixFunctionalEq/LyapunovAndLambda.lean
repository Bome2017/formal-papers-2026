module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gérard Letac, Mauro Piccioni, Jacek
   Wesołowski, "GIG random matrices and a Yang-Baxter extension of the Matsumoto-Yor property",
   arXiv:2602.12713, https://arxiv.org/abs/2602.12713. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12713.Defs
public import Papers.arxiv_2602_12713.JacobianAndDirect
public import Papers.arxiv_2602_12713.MatrixFunctionalEq.MatrixDerivatives
public import Papers.arxiv_2602_12713.MatrixFunctionalEq.ScalingAndSeparation

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# Lyapunov Equation, Trace Symmetry, and Identification of `l`

This module formalizes Section 2.8 (`\label{ll}`, `\eqref{l''}`, `\eqref{trr}`, `\eqref{0}`,
lines 566–671) of Letac, Piccioni, and Wesołowski (`arXiv:2602.12713`), proved under standard
Lean axioms:

1. **`trace_eq_of_symPsi_diff_eq`**: derives `\eqref{trr}` (`tr(f'(y) x) = -tr(g'(x) x y⁻¹ x)`)
   by differentiating along `y⁻¹ + t • β x` via `φ₁(t)` and `φ₂(t)`.
2. **`const_of_lyapunov_and_trace_eq`**: reusable solver showing that any `C^2` function `f` on
   `posDefCone r` satisfying `f (2 • w) = f w`, `-2 Df'(x)[h] = f'(x) h x⁻¹ + x⁻¹ h f'(x)`,
   and `tr(f'(y) x) = tr(f'(x) x y⁻¹ x)` is constant on `posDefCone r`.
3. **`eq_symGrad_second_step_lyapunov` and `identify_l_of_functional_eq`**: derives the Lyapunov
   equation `\eqref{l''}` (`\eqref{F''}`) and proves `l` is constant on `posDefCone r`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2602_12713

private abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℝ

private lemma mat_smul_inv {r : ℕ} {M : Mat r} (hM : M.PosDef) {c : ℝ} (hc : c ≠ 0) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ :=
  Matrix.inv_eq_left_inv <| by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul _ hM.det_pos.ne'.isUnit]

private lemma coe_symCongrCLM_apply {r : ℕ} (M : Mat r) (A : SymMat r) :
    ((Matrix.symmetricCongruenceLinearMap M).toContinuousLinearMap A : Mat r) =
      M * (A : Mat r) * Mᵀ :=
  Matrix.coe_symmetricCongruenceLinearMap_apply M A

/-! ### Section 2.8: Identification of `l` (`\label{ll}`, lines 566–671) -/

private lemma trace_mul_symProj {r : ℕ} (G : SymMat r) (M : Mat r) :
    ((G : Mat r) * (symProj M : Mat r)).trace = ((G : Mat r) * M).trace := by
  rw [symProj_def, mul_smul_comm, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add]
  have htr : ((G : Mat r) * Mᵀ).trace = ((G : Mat r) * M).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      symMat_transpose, Matrix.trace_mul_comm]
  rw [htr, smul_eq_mul]
  ring

/-- Trace symmetry relation obtained by differentiating
`f(u(x, t⁻¹ y)⁻¹) - f(y) = -(g(v(x, t⁻¹ y)⁻¹) - g(x))` at `t = 0⁺`. -/
theorem trace_eq_of_symPsi_diff_eq {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β)
    {f g : SymMat r → ℝ} (hf_diff : DifferentiableOn ℝ f (posDefCone r))
    (hg_diff : DifferentiableOn ℝ g (posDefCone r))
    (hf_scale : ∀ w ∈ posDefCone r, ∀ ρ : ℝ, 0 < ρ → f (ρ • w) = f w)
    (hdiff_eq : ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      f (TauCeti.symmetricInv (symPsi α β x y).1) - f y =
        -(g (TauCeti.symmetricInv (symPsi α β x y).2) - g x)) :
    ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      ((symGrad f y : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)).trace =
        -((symGrad g x : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ) *
          (y : Matrix (Fin r) (Fin r) ℝ)⁻¹ * (x : Matrix (Fin r) (Fin r) ℝ)).trace := by
  intro x hx y hy
  have hdiff_y := hf_diff.differentiableAt ((TauCeti.isOpen_posDefMatrix r).mem_nhds hy)
  have hdiff_x := hg_diff.differentiableAt ((TauCeti.isOpen_posDefMatrix r).mem_nhds hx)
  let δ : ℝ → SymMat r := fun t ↦ TauCeti.symmetricInv (t • β • x + y)
  have hδ_at : HasDerivAt δ
      (-(Matrix.symmetricCongruenceLinearMap (y : Mat r)⁻¹).toContinuousLinearMap (β • x)) 0 := by
    let line : ℝ →L[ℝ] SymMat r := (ContinuousLinearMap.id ℝ ℝ).smulRight (β • x)
    have hpath : HasDerivAt (fun t : ℝ ↦ t • (β • x) + y) (β • x) 0 := by
      simpa [line, one_smul] using line.hasDerivAt.add_const y
    exact (TauCeti.hasFDerivAt_symmetricInv hy.det_pos.ne'.isUnit).comp_hasDerivAt_of_eq
      (0 : ℝ) hpath (by simp)
  have hδ0 : (δ 0 : Mat r) = (y : Mat r)⁻¹ := by
    dsimp [δ]
    rw [zero_smul, zero_add, TauCeti.coe_symmetricInv]
  let L_yx : SymMat r →L[ℝ] SymMat r :=
    LinearMap.toContinuousLinearMap
      { toFun := fun D ↦ symProj ((y : Mat r) * (D : Mat r) * (x : Mat r))
        map_add' := fun A B ↦ Subtype.ext <| by
          simp only [symProj_def, Submodule.coe_add, Matrix.mul_add, Matrix.add_mul,
            Matrix.transpose_add, smul_add]
          abel
        map_smul' := fun c A ↦ Subtype.ext <| by
          simp only [symProj_def, Submodule.coe_smul_of_tower, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.transpose_smul, RingHom.id_apply, smul_add, smul_smul,
            mul_comm c (2 : ℝ)⁻¹] }
  let L_xx : SymMat r →L[ℝ] SymMat r :=
    LinearMap.toContinuousLinearMap
      { toFun := fun D ↦ symProj ((x : Mat r) * (D : Mat r) * (x : Mat r))
        map_add' := fun A B ↦ Subtype.ext <| by
          simp only [symProj_def, Submodule.coe_add, Matrix.mul_add, Matrix.add_mul,
            Matrix.transpose_add, smul_add]
          abel
        map_smul' := fun c A ↦ Subtype.ext <| by
          simp only [symProj_def, Submodule.coe_smul_of_tower, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.transpose_smul, RingHom.id_apply, smul_add, smul_smul,
            mul_comm c (2 : ℝ)⁻¹] }
  let φ₁ : ℝ → SymMat r := fun t ↦ y + (t * (α - β)) • L_yx (δ t)
  let φ₂ : ℝ → SymMat r := fun t ↦ x + (t * (α - β)) • L_xx (δ t)
  have hφ₁0 : φ₁ 0 = y := by dsimp [φ₁]; simp
  have hφ₂0 : φ₂ 0 = x := by dsimp [φ₂]; simp
  have hscal : HasDerivAt (fun t : ℝ ↦ t * (α - β)) (α - β) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (α - β)
  have hφ₁_at : HasDerivAt φ₁ ((α - β) • x) 0 := by
    have hLδ := L_yx.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hδ_at
    refine ((hscal.smul hLδ).const_add y).congr_deriv ?_
    simp only [zero_mul, zero_smul, zero_add, Function.comp_apply]
    congr 1
    apply Subtype.ext
    change (symProj ((y : Mat r) * (δ 0 : Mat r) * (x : Mat r)) : Mat r) = (x : Mat r)
    rw [hδ0, Matrix.mul_nonsing_inv _ hy.det_pos.ne'.isUnit, Matrix.one_mul,
      coe_symProj_of_isSymm (symMat_isSymm x)]
  have hφ₂_at : HasDerivAt φ₂
      ((α - β) • symProj ((x : Mat r) * (y : Mat r)⁻¹ * (x : Mat r))) 0 := by
    have hLδ := L_xx.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hδ_at
    refine ((hscal.smul hLδ).const_add x).congr_deriv ?_
    simp only [zero_mul, zero_smul, zero_add, Function.comp_apply]
    congr 1
    apply Subtype.ext
    change (symProj ((x : Mat r) * (δ 0 : Mat r) * (x : Mat r)) : Mat r) = _
    rw [hδ0]
  have hLHS_at : HasDerivAt (fun t ↦ f (φ₁ t) - f y)
      ((α - β) * ((symGrad f y : Mat r) * (x : Mat r)).trace) 0 := by
    refine ((hdiff_y.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hφ₁_at hφ₁0.symm).sub_const
      (f y)).congr_deriv ?_
    rw [ContinuousLinearMap.map_smul, smul_eq_mul, fderiv_eq_trace_symGrad_mul]
  have hRHS_at : HasDerivAt (fun t ↦ -(g (φ₂ t) - g x))
      (-(α - β) * ((symGrad g x : Mat r) * (x : Mat r) * (y : Mat r)⁻¹ * (x : Mat r)).trace)
      0 := by
    refine (((hdiff_x.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hφ₂_at hφ₂0.symm).sub_const
      (g x)).neg).congr_deriv ?_
    rw [ContinuousLinearMap.map_smul, smul_eq_mul, fderiv_eq_trace_symGrad_mul, trace_mul_symProj,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, neg_mul]
  have hpos_eq : ∀ t : ℝ, 0 < t → f (φ₁ t) - f y = -(g (φ₂ t) - g x) := fun t ht ↦ by
    have htinv : 0 < t⁻¹ := inv_pos.mpr ht
    have hy_t := posDefCone_smul hy htinv
    have huv := symPsi_mem_posDefCone hx hy_t hα.le hβ.le
    have hinv_u := symmetricInv_mem_posDefCone huv.1
    have hsum : ((t • β • x + y : SymMat r) : Mat r) =
        t • ((β • x + t⁻¹ • y : SymMat r) : Mat r) := by
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, smul_add, smul_smul,
        mul_inv_cancel₀ ht.ne', one_smul]
    have hδ_scale : (δ t : Mat r) = t⁻¹ • ((β • x + t⁻¹ • y : SymMat r) : Mat r)⁻¹ := by
      dsimp only [δ]
      rw [TauCeti.coe_symmetricInv, hsum,
        mat_smul_inv (mem_posDefCone_iff.mpr (posDef_smul_add hx hy_t hβ.le)) ht.ne']
    have hβxyt : ((β • x + t⁻¹ • y : SymMat r) : Mat r)⁻¹ *
        ((β • x + t⁻¹ • y : SymMat r) : Mat r) = 1 :=
      Matrix.nonsing_inv_mul _ (posDef_smul_add hx hy_t hβ.le).det_pos.ne'.isUnit
    have h_id_y : ((β • x + t⁻¹ • y : SymMat r) : Mat r)⁻¹ * (t⁻¹ • (y : Mat r)) =
        1 - β • (((β • x + t⁻¹ • y : SymMat r) : Mat r)⁻¹ * (x : Mat r)) := by
      have h1 := hβxyt
      rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Matrix.mul_add, mul_smul_comm] at h1
      exact eq_sub_of_add_eq' h1
    have hu_expr : (TauCeti.symmetricInv (symPsi α β x (t⁻¹ • y)).1 : Mat r) =
        t⁻¹ • (y : Mat r) + (α - β) • ((y : Mat r) * (δ t : Mat r) * (x : Mat r)) := by
      rw [coe_symPsi_fst_inv_eq hα hβ hx hy_t, Submodule.coe_smul_of_tower, Matrix.mul_assoc,
        h_id_y, Matrix.mul_sub, Matrix.mul_one]
      have hcoeff1 : (α / β) • (t⁻¹ • (y : Mat r)) - ((α - β) / β) • (t⁻¹ • (y : Mat r)) =
          t⁻¹ • (y : Mat r) := by
        have hc : α / β - (α - β) / β = 1 := by field_simp [hβ.ne']; ring
        rw [smul_comm (α / β) t⁻¹, smul_comm ((α - β) / β) t⁻¹, ← smul_sub, ← sub_smul, hc,
          one_smul]
      have hcoeff2 : ((α - β) / β) • (β • ((t⁻¹ • (y : Mat r)) *
          (((β • x + t⁻¹ • y : SymMat r) : Mat r)⁻¹ * (x : Mat r)))) =
          (α - β) • ((y : Mat r) * (δ t : Mat r) * (x : Mat r)) := by
        rw [hδ_scale]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.mul_assoc]
        congr 1
        field_simp [hβ.ne']
      rw [mul_smul_comm, smul_sub, hcoeff2, sub_sub_eq_add_sub, add_sub_right_comm, hcoeff1]
    have hsymm_u : ((y : Mat r) * (δ t : Mat r) * (x : Mat r))ᵀ =
        (y : Mat r) * (δ t : Mat r) * (x : Mat r) := by
      have hu_symm := symMat_transpose (TauCeti.symmetricInv (symPsi α β x (t⁻¹ • y)).1)
      rw [hu_expr, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
        symMat_transpose] at hu_symm
      have hsmul_t := congrArg ((α - β)⁻¹ • ·) (add_left_cancel hu_symm)
      simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hαβ)] using hsmul_t
    have hφ₁_eq : φ₁ t = t • TauCeti.symmetricInv (symPsi α β x (t⁻¹ • y)).1 := by
      apply Subtype.ext
      have hsym_coe : (L_yx (δ t) : Mat r) = (y : Mat r) * (δ t : Mat r) * (x : Mat r) :=
        coe_symProj_of_isSymm hsymm_u
      dsimp only [φ₁]
      rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, hsym_coe,
        hu_expr, smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, smul_smul]
    have hφ₂_eq : φ₂ t = TauCeti.symmetricInv (symPsi α β x (t⁻¹ • y)).2 := by
      apply Subtype.ext
      have hsym_xx : ((x : Mat r) * (δ t : Mat r) * (x : Mat r))ᵀ =
          (x : Mat r) * (δ t : Mat r) * (x : Mat r) := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, symMat_transpose, symMat_transpose,
          Matrix.mul_assoc]
      have hsym_coe : (L_xx (δ t) : Mat r) = (x : Mat r) * (δ t : Mat r) * (x : Mat r) :=
        coe_symProj_of_isSymm hsym_xx
      dsimp only [φ₂]
      rw [Submodule.coe_add, Submodule.coe_smul_of_tower, hsym_coe,
        coe_symPsi_snd_inv_eq hα hβ hx hy_t, hδ_scale, mul_smul_comm, smul_mul_assoc, smul_smul,
        mul_comm t (α - β), mul_assoc, mul_inv_cancel₀ ht.ne', mul_one]
    rw [hφ₁_eq, hφ₂_eq, hf_scale _ hinv_u t ht]
    have hinv_eq := hdiff_eq x hx (t⁻¹ • y) hy_t
    rwa [hf_scale y hy t⁻¹ htinv] at hinv_eq
  have hev_eq : (fun t ↦ f (φ₁ t) - f y) =ᶠ[𝓝[>] (0 : ℝ)] fun t ↦ -(g (φ₂ t) - g x) :=
    eventually_nhdsWithin_of_forall fun t ht ↦ hpos_eq t ht
  have hd_eq : (α - β) * ((symGrad f y : Mat r) * (x : Mat r)).trace =
      -(α - β) * ((symGrad g x : Mat r) * (x : Mat r) * (y : Mat r)⁻¹ * (x : Mat r)).trace :=
    (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv (Ioi 0) (hLHS_at.hasDerivWithinAt)
      ((hRHS_at.hasDerivWithinAt).congr_of_eventuallyEq hev_eq (by simp [hφ₁0, hφ₂0]))
  have hne : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  calc ((symGrad f y : Mat r) * (x : Mat r)).trace
      = (α - β)⁻¹ * ((α - β) * ((symGrad f y : Mat r) * (x : Mat r)).trace) := by
          field_simp [hne]
    _ = (α - β)⁻¹ * (-(α - β) *
          ((symGrad g x : Mat r) * (x : Mat r) * (y : Mat r)⁻¹ * (x : Mat r)).trace) := by
          rw [hd_eq]
    _ = -((symGrad g x : Mat r) * (x : Mat r) * (y : Mat r)⁻¹ * (x : Mat r)).trace := by
          field_simp [hne]

/-- Lyapunov and trace equation solver: if `f` is `C^2` on `posDefCone r`, invariant under
scaling by `2`, and its gradient satisfies `-2 Df'(x)[h] = f'(x) h x⁻¹ + x⁻¹ h f'(x)` and
`tr(f'(y) x) = tr(f'(x) x y⁻¹ x)`, then `f` is constant on `posDefCone r`. -/
theorem const_of_lyapunov_and_trace_eq {r : ℕ} {f : SymMat r → ℝ}
    (hf_cd : ContDiffOn ℝ 2 f (posDefCone r))
    (hf_two : ∀ w ∈ posDefCone r, f ((2 : ℝ) • w) = f w)
    (hlyap : ∀ x ∈ posDefCone r, ∀ h : SymMat r,
      (-2 : ℝ) • (fderiv ℝ (symGrad f) x h : Matrix (Fin r) (Fin r) ℝ) =
        (symGrad f x : Matrix (Fin r) (Fin r) ℝ) * (h : Matrix (Fin r) (Fin r) ℝ) *
          (x : Matrix (Fin r) (Fin r) ℝ)⁻¹ +
        (x : Matrix (Fin r) (Fin r) ℝ)⁻¹ * (h : Matrix (Fin r) (Fin r) ℝ) *
          (symGrad f x : Matrix (Fin r) (Fin r) ℝ))
    (htr : ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      ((symGrad f y : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)).trace =
        ((symGrad f x : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ) *
          (y : Matrix (Fin r) (Fin r) ℝ)⁻¹ * (x : Matrix (Fin r) (Fin r) ℝ)).trace) :
    ∃ γ : ℝ, ∀ w ∈ posDefCone r, f w = γ := by
  by_cases hr : r = 0
  · subst hr
    exact ⟨f (symOne 0), fun w _ ↦ congrArg f (Subsingleton.elim w (symOne 0))⟩
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
  have hf_diff : DifferentiableOn ℝ f (posDefCone r) := hf_cd.differentiableOn (by norm_num)
  have hgrad_diff := differentiableOn_symGrad hf_cd
  have hsymm_inv (z : SymMat r) : ((z : Mat r)⁻¹)ᵀ = (z : Mat r)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, symMat_transpose]
  have htr_yx : ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      (x : Mat r) * (symGrad f y : Mat r) * (y : Mat r) +
        (y : Mat r) * (symGrad f y : Mat r) * (x : Mat r) =
      (2 : ℝ) • ((x : Mat r) * (symGrad f x : Mat r) * (x : Mat r)) := by
    intro x hx y hy
    let X : Mat r := (x : Mat r)
    let Y : Mat r := (y : Mat r)
    let Gy : Mat r := (symGrad f y : Mat r)
    let Gx : Mat r := (symGrad f x : Mat r)
    have hmat_inv_eq : Y⁻¹ * X * Gy + Gy * X * Y⁻¹ = (2 : ℝ) • (Y⁻¹ * X * Gx * X * Y⁻¹) := by
      have hS1 : (Y⁻¹ * X * Gy + Gy * X * Y⁻¹)ᵀ = Y⁻¹ * X * Gy + Gy * X * Y⁻¹ := by
        rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_mul, hsymm_inv y, symMat_transpose, symMat_transpose, add_comm]
        simp only [Matrix.mul_assoc]
        rfl
      have hS2 : ((2 : ℝ) • (Y⁻¹ * X * Gx * X * Y⁻¹))ᵀ =
          (2 : ℝ) • (Y⁻¹ * X * Gx * X * Y⁻¹) := by
        rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_mul, hsymm_inv y, symMat_transpose, symMat_transpose]
        simp only [Matrix.mul_assoc]
        rfl
      let M1 : SymMat r := ⟨Y⁻¹ * X * Gy + Gy * X * Y⁻¹, hS1⟩
      let M2 : SymMat r := ⟨(2 : ℝ) • (Y⁻¹ * X * Gx * X * Y⁻¹), hS2⟩
      suffices M1 = M2 from congrArg Subtype.val this
      ext i j
      rw [← TauCeti.trace_symmetricEntry_mul_coe i j M1,
        ← TauCeti.trace_symmetricEntry_mul_coe i j M2]
      let E := TauCeti.symmetricEntry i j
      let path : ℝ →L[ℝ] SymMat r := (ContinuousLinearMap.id ℝ ℝ).smulRight E
      have hpath : HasDerivAt (fun t : ℝ ↦ y + t • E) E 0 := by
        simpa [path] using path.hasDerivAt.const_add y
      have hL1 : HasDerivAt (fun t : ℝ ↦ ((symGrad f (y + t • E) : Mat r) * X).trace)
          ((fderiv ℝ (symGrad f) y E : Mat r) * X).trace 0 := by
        let L : SymMat r →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
          { toFun := fun M ↦ ((M : Mat r) * X).trace
            map_add' := fun A B ↦ by simp only [Submodule.coe_add, Matrix.add_mul, Matrix.trace_add]
            map_smul' := fun c A ↦ by
              simp only [Submodule.coe_smul_of_tower, smul_mul_assoc, Matrix.trace_smul,
                smul_eq_mul, RingHom.id_apply] }
        have hG := (hgrad_diff.differentiableAt
          ((TauCeti.isOpen_posDefMatrix r).mem_nhds hy)).hasFDerivAt
        exact ((L.hasFDerivAt.comp y hG).comp_hasDerivAt_of_eq 0 hpath (by simp)).congr_deriv rfl
      have hR1 : HasDerivAt (fun t : ℝ ↦
          (Gx * X * ((TauCeti.symmetricInv (y + t • E) : SymMat r) : Mat r) * X).trace)
          (-(Gx * X * Y⁻¹ * (E : Mat r) * Y⁻¹ * X).trace) 0 := by
        let L : SymMat r →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
          { toFun := fun M ↦ (Gx * X * (M : Mat r) * X).trace
            map_add' := fun A B ↦ by
              simp only [Submodule.coe_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
            map_smul' := fun c A ↦ by
              simp only [Submodule.coe_smul_of_tower, mul_smul_comm, smul_mul_assoc,
                Matrix.trace_smul, smul_eq_mul, RingHom.id_apply] }
        have hinv := (TauCeti.hasFDerivAt_symmetricInv hy.det_pos.ne'.isUnit).comp_hasDerivAt_of_eq
          0 hpath (by simp)
        refine (L.hasFDerivAt.comp_hasDerivAt 0 hinv).congr_deriv ?_
        dsimp only [Function.comp_apply, L, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk]
        change (Gx * X * ((-(Matrix.symmetricCongruenceLinearMap
          (y : Mat r)⁻¹).toContinuousLinearMap E : SymMat r) : Mat r) * X).trace = _
        rw [Submodule.coe_neg, coe_symCongrCLM_apply, hsymm_inv y]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
        rfl
      have hev : (fun t : ℝ ↦ (Gx * X * ((TauCeti.symmetricInv (y + t • E) : SymMat r) : Mat r) *
          X).trace) =ᶠ[𝓝 0] fun t ↦ ((symGrad f (y + t • E) : Mat r) * X).trace := by
        have hopen : IsOpen (posDefCone r) := TauCeti.isOpen_posDefMatrix r
        have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), y + t • E ∈ posDefCone r :=
          (continuous_const.add path.continuous).continuousAt.preimage_mem_nhds
            (hopen.mem_nhds (by simpa [path] using hy))
        filter_upwards [hmem] with t ht
        rw [TauCeti.coe_symmetricInv]
        exact (htr x hx (y + t • E) ht).symm
      have hd := (hL1.congr_of_eventuallyEq hev).unique hR1
      have h_lhs : -2 * ((fderiv ℝ (symGrad f) y E : Mat r) * X).trace =
          ((E : Mat r) * (M1 : Mat r)).trace := by
        rw [show -2 * ((fderiv ℝ (symGrad f) y E : Mat r) * X).trace =
            ((-2 : ℝ) • (fderiv ℝ (symGrad f) y E : Mat r) * X).trace by
              rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul],
          hlyap y hy E, Matrix.add_mul, Matrix.trace_add]
        have hc1 : (Gy * (E : Mat r) * Y⁻¹ * X).trace = ((E : Mat r) * (Y⁻¹ * X * Gy)).trace := by
          rw [Matrix.mul_assoc Gy (E : Mat r), Matrix.mul_assoc Gy,
            Matrix.trace_mul_comm Gy]
          simp only [Matrix.mul_assoc]
        have hc2 : (Y⁻¹ * (E : Mat r) * Gy * X).trace = ((E : Mat r) * (Gy * X * Y⁻¹)).trace := by
          rw [Matrix.mul_assoc Y⁻¹ (E : Mat r), Matrix.mul_assoc Y⁻¹,
            Matrix.trace_mul_comm Y⁻¹]
          simp only [Matrix.mul_assoc]
        rw [hc1, hc2, ← Matrix.trace_add, ← Matrix.mul_add]
      have h_rhs : -2 * -(Gx * X * Y⁻¹ * (E : Mat r) * Y⁻¹ * X).trace =
          ((E : Mat r) * (M2 : Mat r)).trace := by
        have hc : (Gx * X * Y⁻¹ * (E : Mat r) * Y⁻¹ * X).trace =
            ((E : Mat r) * (Y⁻¹ * X * Gx * X * Y⁻¹)).trace := by
          simpa only [Matrix.mul_assoc] using
            Matrix.trace_mul_comm (Gx * X * Y⁻¹) ((E : Mat r) * Y⁻¹ * X)
        change -2 * -(Gx * X * Y⁻¹ * (E : Mat r) * Y⁻¹ * X).trace =
          ((E : Mat r) * ((2 : ℝ) • (Y⁻¹ * X * Gx * X * Y⁻¹))).trace
        rw [mul_neg, neg_mul, neg_neg, hc, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
      rw [← h_lhs, ← h_rhs, hd]
    have hmul_lr := congrArg (fun M ↦ Y * M * Y) hmat_inv_eq
    have hyu := hy.det_pos.ne'.isUnit
    have hYi : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv Y hyu
    have hiY : Y⁻¹ * Y = 1 := Matrix.nonsing_inv_mul Y hyu
    have hl : Y * (Y⁻¹ * X * Gy + Gy * X * Y⁻¹) * Y = X * Gy * Y + Y * Gy * X := by
      calc Y * (Y⁻¹ * X * Gy + Gy * X * Y⁻¹) * Y
          = (Y * Y⁻¹) * (X * Gy * Y) + (Y * Gy * X) * (Y⁻¹ * Y) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = X * Gy * Y + Y * Gy * X := by rw [hYi, hiY, Matrix.one_mul, Matrix.mul_one]
    have hr' : Y * ((2 : ℝ) • (Y⁻¹ * X * Gx * X * Y⁻¹)) * Y = (2 : ℝ) • (X * Gx * X) := by
      calc Y * ((2 : ℝ) • (Y⁻¹ * X * Gx * X * Y⁻¹)) * Y
          = (2 : ℝ) • ((Y * Y⁻¹) * (X * Gx * X) * (Y⁻¹ * Y)) := by
              rw [mul_smul_comm, smul_mul_assoc]
              simp only [Matrix.mul_assoc]
        _ = (2 : ℝ) • (X * Gx * X) := by rw [hYi, hiY, Matrix.one_mul, Matrix.mul_one]
    rw [hl, hr'] at hmul_lr
    exact hmul_lr
  let c : SymMat r := symGrad f (symOne r)
  have hG_eq : ∀ x ∈ posDefCone r,
      (symGrad f x : Mat r) = (2 : ℝ)⁻¹ • ((c : Mat r) * (x : Mat r)⁻¹ +
        (x : Mat r)⁻¹ * (c : Mat r)) := fun x hx ↦ by
    have he := htr_yx x hx (symOne r) (symOne_mem_posDefCone r)
    change (x : Mat r) * (c : Mat r) * 1 + 1 * (c : Mat r) * (x : Mat r) =
      (2 : ℝ) • ((x : Mat r) * (symGrad f x : Mat r) * (x : Mat r)) at he
    rw [Matrix.mul_one, Matrix.one_mul] at he
    have hxi := congrArg (fun M ↦ (x : Mat r)⁻¹ * M * (x : Mat r)⁻¹) he
    have hxu := hx.det_pos.ne'.isUnit
    have hx1 : (x : Mat r)⁻¹ * (x : Mat r) = 1 := Matrix.nonsing_inv_mul _ hxu
    have hx2 : (x : Mat r) * (x : Mat r)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hxu
    have hl : (x : Mat r)⁻¹ * ((x : Mat r) * (c : Mat r) + (c : Mat r) * (x : Mat r)) *
        (x : Mat r)⁻¹ = (c : Mat r) * (x : Mat r)⁻¹ + (x : Mat r)⁻¹ * (c : Mat r) := by
      calc (x : Mat r)⁻¹ * ((x : Mat r) * (c : Mat r) + (c : Mat r) * (x : Mat r)) * (x : Mat r)⁻¹
          = ((x : Mat r)⁻¹ * (x : Mat r)) * ((c : Mat r) * (x : Mat r)⁻¹) +
              ((x : Mat r)⁻¹ * (c : Mat r)) * ((x : Mat r) * (x : Mat r)⁻¹) := by
                simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = (c : Mat r) * (x : Mat r)⁻¹ + (x : Mat r)⁻¹ * (c : Mat r) := by
              rw [hx1, hx2, Matrix.one_mul, Matrix.mul_one]
    have hr' : (x : Mat r)⁻¹ * ((2 : ℝ) • ((x : Mat r) * (symGrad f x : Mat r) * (x : Mat r))) *
        (x : Mat r)⁻¹ = (2 : ℝ) • (symGrad f x : Mat r) := by
      calc (x : Mat r)⁻¹ * ((2 : ℝ) • ((x : Mat r) * (symGrad f x : Mat r) * (x : Mat r))) *
            (x : Mat r)⁻¹
          = (2 : ℝ) • (((x : Mat r)⁻¹ * (x : Mat r)) * (symGrad f x : Mat r) *
              ((x : Mat r) * (x : Mat r)⁻¹)) := by
                rw [mul_smul_comm, smul_mul_assoc]
                simp only [Matrix.mul_assoc]
        _ = (2 : ℝ) • (symGrad f x : Mat r) := by rw [hx1, hx2, Matrix.one_mul, Matrix.mul_one]
    rw [hl, hr'] at hxi
    simpa [smul_smul] using congrArg ((2 : ℝ)⁻¹ • ·) hxi.symm
  have hcomm_y : ∀ y ∈ posDefCone r, (c : Mat r) * (y : Mat r) = (y : Mat r) * (c : Mat r) := by
    intro y hy
    have he := htr_yx (symOne r) (symOne_mem_posDefCone r) y hy
    change 1 * (symGrad f y : Mat r) * (y : Mat r) + (y : Mat r) * (symGrad f y : Mat r) * 1 =
      (2 : ℝ) • (1 * (c : Mat r) * 1) at he
    rw [Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, hG_eq y hy] at he
    have hyu := hy.det_pos.ne'.isUnit
    have h1 : (y : Mat r)⁻¹ * (y : Mat r) = 1 := Matrix.nonsing_inv_mul _ hyu
    have h2 : (y : Mat r) * (y : Mat r)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hyu
    have h2he : ((c : Mat r) + (y : Mat r)⁻¹ * (c : Mat r) * (y : Mat r)) +
        ((y : Mat r) * (c : Mat r) * (y : Mat r)⁻¹ + (c : Mat r)) = (4 : ℝ) • (c : Mat r) := by
      have h := congrArg ((2 : ℝ) • ·) he
      have hL : (2 : ℝ) • ((2 : ℝ)⁻¹ • ((c : Mat r) * (y : Mat r)⁻¹ + (y : Mat r)⁻¹ * (c : Mat r)) *
            (y : Mat r) + (y : Mat r) * ((2 : ℝ)⁻¹ • ((c : Mat r) * (y : Mat r)⁻¹ +
              (y : Mat r)⁻¹ * (c : Mat r)))) =
          ((c : Mat r) + (y : Mat r)⁻¹ * (c : Mat r) * (y : Mat r)) +
            ((y : Mat r) * (c : Mat r) * (y : Mat r)⁻¹ + (c : Mat r)) := by
        rw [smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
          mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul, one_smul,
          Matrix.add_mul, Matrix.mul_add]
        have ha : (c : Mat r) * (y : Mat r)⁻¹ * (y : Mat r) = (c : Mat r) := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one]
        have hb : (y : Mat r) * ((y : Mat r)⁻¹ * (c : Mat r)) = (c : Mat r) := by
          rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
        rw [ha, hb, Matrix.mul_assoc (y : Mat r) (c : Mat r)]
      have hR : (2 : ℝ) • ((2 : ℝ) • ((1 : Mat r) * (c : Mat r))) = (4 : ℝ) • (c : Mat r) := by
        rw [Matrix.one_mul, smul_smul]
        norm_num
      rw [hL, hR] at h
      exact h
    have hyinv_sq : (y : Mat r)⁻¹ * (c : Mat r) * (y : Mat r) +
        (y : Mat r) * (c : Mat r) * (y : Mat r)⁻¹ = (2 : ℝ) • (c : Mat r) := by
      have h4 : (2 : ℝ) • (c : Mat r) + ((y : Mat r)⁻¹ * (c : Mat r) * (y : Mat r) +
          (y : Mat r) * (c : Mat r) * (y : Mat r)⁻¹) = (4 : ℝ) • (c : Mat r) := by
        calc (2 : ℝ) • (c : Mat r) + ((y : Mat r)⁻¹ * (c : Mat r) * (y : Mat r) +
              (y : Mat r) * (c : Mat r) * (y : Mat r)⁻¹)
            = ((c : Mat r) + (y : Mat r)⁻¹ * (c : Mat r) * (y : Mat r)) +
                ((y : Mat r) * (c : Mat r) * (y : Mat r)⁻¹ + (c : Mat r)) := by
                  rw [two_smul]
                  abel
          _ = (4 : ℝ) • (c : Mat r) := h2he
      calc (y : Mat r)⁻¹ * (c : Mat r) * (y : Mat r) + (y : Mat r) * (c : Mat r) * (y : Mat r)⁻¹
          = (4 : ℝ) • (c : Mat r) - (2 : ℝ) • (c : Mat r) := eq_sub_of_add_eq' h4
        _ = (2 : ℝ) • (c : Mat r) := by rw [← sub_smul]; norm_num
    have hsq : (c : Mat r) * (y : Mat r) ^ 2 + (y : Mat r) ^ 2 * (c : Mat r) -
        (2 : ℝ) • ((y : Mat r) * (c : Mat r) * (y : Mat r)) = 0 := by
      have hlhs_y : (y : Mat r) * ((y : Mat r)⁻¹ * (c : Mat r) * (y : Mat r) +
          (y : Mat r) * (c : Mat r) * (y : Mat r)⁻¹) * (y : Mat r) =
          (c : Mat r) * (y : Mat r) ^ 2 + (y : Mat r) ^ 2 * (c : Mat r) := by
        simp only [Matrix.mul_add, Matrix.add_mul]
        have ha : (y : Mat r) * ((y : Mat r)⁻¹ * (c : Mat r) * (y : Mat r)) * (y : Mat r) =
            (c : Mat r) * (y : Mat r) ^ 2 := by
          calc (y : Mat r) * ((y : Mat r)⁻¹ * (c : Mat r) * (y : Mat r)) * (y : Mat r)
              = ((y : Mat r) * (y : Mat r)⁻¹) *
                  ((c : Mat r) * ((y : Mat r) * (y : Mat r))) := by
                    simp only [Matrix.mul_assoc]
            _ = (c : Mat r) * (y : Mat r) ^ 2 := by rw [h2, Matrix.one_mul, sq]
        have hb : (y : Mat r) * ((y : Mat r) * (c : Mat r) * (y : Mat r)⁻¹) * (y : Mat r) =
            (y : Mat r) ^ 2 * (c : Mat r) := by
          calc (y : Mat r) * ((y : Mat r) * (c : Mat r) * (y : Mat r)⁻¹) * (y : Mat r)
              = (((y : Mat r) * (y : Mat r)) * (c : Mat r)) *
                  ((y : Mat r)⁻¹ * (y : Mat r)) := by
                    simp only [Matrix.mul_assoc]
            _ = (y : Mat r) ^ 2 * (c : Mat r) := by rw [h1, Matrix.mul_one, sq]
        rw [ha, hb]
      have hm := congrArg (fun M ↦ (y : Mat r) * M * (y : Mat r)) hyinv_sq
      rw [hlhs_y, mul_smul_comm, smul_mul_assoc] at hm
      exact sub_eq_zero.mpr hm
    let D : Mat r := (c : Mat r) * (y : Mat r) - (y : Mat r) * (c : Mat r)
    have hDT : Dᵀ = -D := by
      dsimp only [D]
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        symMat_transpose, symMat_transpose, neg_sub]
    have htrD : (Dᵀ * D).trace = 0 := by
      have hsub := congrArg (fun M ↦ (M * (c : Mat r)).trace) hsq
      rw [Matrix.zero_mul, Matrix.trace_zero] at hsub
      have hc1 : ((c : Mat r) * (y : Mat r) ^ 2 * (c : Mat r)).trace =
          ((c : Mat r) * (y : Mat r) * ((y : Mat r) * (c : Mat r))).trace := by
        simp only [sq, Matrix.mul_assoc]
      have hc2 : ((y : Mat r) ^ 2 * (c : Mat r) * (c : Mat r)).trace =
          ((y : Mat r) * (c : Mat r) * ((c : Mat r) * (y : Mat r))).trace := by
        rw [sq, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (y : Mat r)]
        simp only [Matrix.mul_assoc]
      have hc3 : ((y : Mat r) * (c : Mat r) * (y : Mat r) * (c : Mat r)).trace =
          ((c : Mat r) * (y : Mat r) * ((c : Mat r) * (y : Mat r))).trace := by
        rw [Matrix.trace_mul_comm ((y : Mat r) * (c : Mat r) * (y : Mat r)) (c : Mat r)]
        simp only [Matrix.mul_assoc]
      have hDTmul : Dᵀ * D =
          ((y : Mat r) * (c : Mat r) * ((c : Mat r) * (y : Mat r)) +
            (c : Mat r) * (y : Mat r) * ((y : Mat r) * (c : Mat r))) -
          ((y : Mat r) * (c : Mat r) * ((y : Mat r) * (c : Mat r)) +
            (c : Mat r) * (y : Mat r) * ((c : Mat r) * (y : Mat r))) := by
        rw [hDT]
        dsimp only [D]
        simp only [neg_sub, Matrix.sub_mul, Matrix.mul_sub]
        abel
      rw [hDTmul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add, ← hc1, ← hc2, ← hc3]
      simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add, smul_mul_assoc,
        Matrix.trace_smul, smul_eq_mul] at hsub
      simp only [Matrix.mul_assoc] at hsub ⊢
      linarith
    have hD0 : D = 0 := by
      ext i j
      have hsum : ∑ k : Fin r, ∑ l : Fin r, D k l ^ 2 = 0 := by
        simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq,
          Finset.sum_comm (f := fun i j ↦ D j i * D j i)] using htrD
      have hrow : ∑ l : Fin r, D i l ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
          Finset.sum_nonneg (fun l _ ↦ sq_nonneg (D k l)))).mp hsum i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun l _ ↦ sq_nonneg (D i l))).mp hrow j (Finset.mem_univ j))
    exact sub_eq_zero.mp hD0
  have hc_comm_entry (i j : Fin r) :
      (c : Mat r) * (TauCeti.symmetricEntry i j : Mat r) =
        (TauCeti.symmetricEntry i j : Mat r) * (c : Mat r) := by
    let E := TauCeti.symmetricEntry i j
    let path : ℝ →L[ℝ] SymMat r := (ContinuousLinearMap.id ℝ ℝ).smulRight E
    have hopen : IsOpen (posDefCone r) := TauCeti.isOpen_posDefMatrix r
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), symOne r + t • E ∈ posDefCone r :=
      (continuous_const.add path.continuous).continuousAt.preimage_mem_nhds
        (hopen.mem_nhds (by simpa [path] using symOne_mem_posDefCone r))
    obtain ⟨δ, hδ_pos, hδ_mem⟩ := Metric.eventually_nhds_iff.mp hmem
    have hy : symOne r + (δ / 2) • E ∈ posDefCone r := hδ_mem <| by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos
    have hc := hcomm_y _ hy
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Matrix.mul_add, Matrix.add_mul,
      mul_smul_comm, smul_mul_assoc] at hc
    change (c : Mat r) * 1 + (δ / 2) • ((c : Mat r) * (E : Mat r)) =
      1 * (c : Mat r) + (δ / 2) • ((E : Mat r) * (c : Mat r)) at hc
    rw [Matrix.mul_one, Matrix.one_mul] at hc
    exact smul_right_injective (Mat r) (half_pos hδ_pos).ne' (add_left_cancel hc)
  let κ : ℝ := (c : Mat r) ⟨0, hr_pos⟩ ⟨0, hr_pos⟩
  have hc_scalar : (c : Mat r) = κ • 1 := by
    have hE_diag (j : Fin r) :
        (TauCeti.symmetricEntry j j : Mat r) = Matrix.single j j (1 : ℝ) := by
      rw [TauCeti.coe_symmetricEntry, ← two_smul ℝ (Matrix.single j j (1 : ℝ)), one_div,
        inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hdiag_comm (i j : Fin r) (hij : i ≠ j) : (c : Mat r) i j = 0 := by
      have h := congrArg (fun M : Mat r ↦ M i j) (hc_comm_entry j j)
      rw [hE_diag j] at h
      simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero] at h
      simpa [hij, hij.symm] using h
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi0 : i = ⟨0, hr_pos⟩
      · subst hi0
        simp [κ]
      · have h := congrArg (fun M : Mat r ↦ M ⟨0, hr_pos⟩ i) (hc_comm_entry ⟨0, hr_pos⟩ i)
        simp only [Matrix.mul_apply, TauCeti.coe_symmetricEntry, Matrix.smul_apply,
          Matrix.add_apply, Matrix.single_apply, smul_eq_mul, one_div] at h
        rw [Finset.sum_eq_single ⟨0, hr_pos⟩ _ (by simp), Finset.sum_eq_single i _ (by simp)] at h
        · simp only [hi0, Ne.symm hi0, and_self, ↓reduceIte] at h
          have hcii : (c : Mat r) ⟨0, hr_pos⟩ ⟨0, hr_pos⟩ = (c : Mat r) i i := by linarith
          change (c : Mat r) i i = (κ • (1 : Mat r)) i i
          simp [κ, hcii]
        · intro k _ hk; simp [hk.symm, hi0]
        · intro k _ hk; simp [hk.symm, Ne.symm hi0]
    · simp [hdiag_comm i j hij, Matrix.one_apply_ne hij]
  have hG_kappa : ∀ x ∈ posDefCone r, (symGrad f x : Mat r) = κ • (x : Mat r)⁻¹ := fun x hx ↦ by
    rw [hG_eq x hx, hc_scalar, smul_mul_assoc, mul_smul_comm, one_mul, Matrix.mul_one, ← two_smul ℝ,
      smul_smul]
    norm_num
  have hκ_zero : κ = 0 := by
    let g : ℝ → ℝ := fun t ↦ f (t • symOne r) - κ * (r : ℝ) * Real.log t
    have hline_at (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s • symOne r) (symOne r) t := by
      simpa using (hasDerivAt_id t).smul_const (symOne r)
    have hg_zero : ∀ t ∈ Ioi (0 : ℝ), deriv g t = 0 := fun t (ht : 0 < t) ↦ by
      have htw := posDefCone_smul (symOne_mem_posDefCone r) ht
      have hfd := (hf_diff.differentiableAt
        ((TauCeti.isOpen_posDefMatrix r).mem_nhds htw)).hasFDerivAt
      have hf_d : HasDerivAt (fun s : ℝ ↦ f (s • symOne r)) (κ * (r : ℝ) / t) t := by
        refine (hfd.comp_hasDerivAt t (hline_at t)).congr_deriv ?_
        rw [fderiv_eq_trace_symGrad_mul, hG_kappa _ htw, Submodule.coe_smul_of_tower,
          mat_smul_inv (symOne_mem_posDefCone r) ht.ne']
        change ((κ • (t⁻¹ • (1 : Mat r)⁻¹)) * 1).trace = _
        simp only [inv_one, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
          smul_eq_mul]
        ring
      have hlog_d : HasDerivAt (fun s : ℝ ↦ κ * (r : ℝ) * Real.log s) (κ * (r : ℝ) / t) t := by
        simpa [mul_div_assoc, div_eq_mul_inv] using
          (Real.hasDerivAt_log ht.ne').const_mul (κ * (r : ℝ))
      exact ((hf_d.sub hlog_d).congr_deriv (sub_self _)).deriv
    have hg_diff : DifferentiableOn ℝ g (Ioi (0 : ℝ)) := fun t (ht : 0 < t) ↦ by
      have htw := posDefCone_smul (symOne_mem_posDefCone r) ht
      have hfd := (hf_diff.differentiableAt
        ((TauCeti.isOpen_posDefMatrix r).mem_nhds htw)).hasFDerivAt
      exact ((hfd.comp_hasDerivAt t (hline_at t)).sub ((Real.hasDerivAt_log ht.ne').const_mul
        (κ * (r : ℝ)))).differentiableAt.differentiableWithinAt
    have h12 := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hg_diff
      (fun t ht ↦ hg_zero t ht) (by norm_num : (2 : ℝ) ∈ Ioi 0) (by norm_num : (1 : ℝ) ∈ Ioi 0)
    dsimp only [g] at h12
    rw [one_smul, Real.log_one, mul_zero, sub_zero, hf_two _ (symOne_mem_posDefCone r)] at h12
    have hmul0 : κ * ((r : ℝ) * Real.log 2) = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_right
      (mul_ne_zero (Nat.cast_ne_zero.mpr hr) (ne_of_gt (Real.log_pos (by norm_num))))
  have hgrad_zero : ∀ x ∈ posDefCone r, fderiv ℝ f x = 0 := fun x hx ↦ by
    ext h
    rw [zero_apply, fderiv_eq_trace_symGrad_mul, hG_kappa x hx, hκ_zero, zero_smul,
      Matrix.zero_mul, Matrix.trace_zero]
  exact ⟨f (symOne r), is_const_on_posDefCone_of_fderiv_eq_zero hf_diff hgrad_zero⟩

section LyapunovStep2

open scoped Matrix.Norms.Frobenius

private lemma lyapunov_step2_lhs_eq_rhs {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f g : SymMat r → ℝ} (hf_diff : DifferentiableOn ℝ f (posDefCone r))
    (hg_diff : DifferentiableOn ℝ g (posDefCone r))
    (heq : ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      f (TauCeti.symmetricInv (symPsi α β x y).1) -
        g (TauCeti.symmetricInv (symPsi α β x y).2) = g y - f x)
    {x : SymMat r} (hx : x ∈ posDefCone r)
    (φ : SymMat r → Mat r) (hφ_eq : ∀ y, φ y = ((β • x + y : SymMat r) : Mat r)⁻¹ * (y : Mat r))
    (hφt_val : ∀ z : SymMat r, (φ z)ᵀ = (z : Mat r) * ((β • x + z : SymMat r) : Mat r)⁻¹) :
    (fun y : SymMat r ↦ (α - β) • (φ y *
        ((symGrad f (TauCeti.symmetricInv (symPsi α β x y).1) : Mat r) +
          β⁻¹ • (symGrad g (TauCeti.symmetricInv (symPsi α β x y).2) : Mat r)) * (φ y)ᵀ)) =ᶠ[𝓝 x]
      (fun y : SymMat r ↦
        (α / β) • (symGrad g (TauCeti.symmetricInv (symPsi α β x y).2) : Mat r) -
          (symGrad f x : Mat r)) := by
  filter_upwards [(TauCeti.isOpen_posDefMatrix r).mem_nhds hx] with y hy
  have h1 := eq_symGrad_add_of_symPsi_inv_eq (q := g) hα hβ hf_diff hg_diff hf_diff 1 (-1) (-1)
    (fun x' hx' y' hy' ↦ by
      have := heq x' hx' y' hy'
      rw [one_mul, neg_one_mul, neg_one_mul]
      linarith) hx hy
  have hsm : (α - β) • (φ y * (symGrad f (TauCeti.symmetricInv (symPsi α β x y).1) : Mat r) *
        (φ y)ᵀ) +
      ((-1) * (α / β)) • (symGrad g (TauCeti.symmetricInv (symPsi α β x y).2) : Mat r) -
      ((-1) * ((α - β) / β)) •
        (φ y * (symGrad g (TauCeti.symmetricInv (symPsi α β x y).2) : Mat r) * (φ y)ᵀ) =
      (-1 : ℝ) • (symGrad f x : Mat r) := by
    rw [← hφt_val y, ← hφ_eq y] at h1
    simpa only [one_smul] using h1
  have h0 := sub_eq_zero.mpr hsm
  apply sub_eq_zero.mp
  rw [← h0]
  simp only [Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc,
    smul_add, smul_smul, div_eq_mul_inv]
  module

private lemma lyapunov_step2_hd_h {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f g : SymMat r → ℝ} (hf_cd : ContDiffOn ℝ 2 f (posDefCone r))
    (hg_cd : ContDiffOn ℝ 2 g (posDefCone r))
    (heq : ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      f (TauCeti.symmetricInv (symPsi α β x y).1) -
        g (TauCeti.symmetricInv (symPsi α β x y).2) = g y - f x)
    {x : SymMat r} (hx : x ∈ posDefCone r) (h : SymMat r) :
    let uv1 := TauCeti.symmetricInv (symPsi α β x x).1
    let uv2 := TauCeti.symmetricInv (symPsi α β x x).2
    let Gsum : Mat r := (symGrad f uv1 : Mat r) + β⁻¹ • (symGrad g uv2 : Mat r)
    let DGu : Mat r :=
      (fderiv ℝ (symGrad f) uv1 (h + (β * (α - β)) • ((β + 1)⁻¹ ^ 2 • h)) : Mat r)
    let DGv : Mat r := (fderiv ℝ (symGrad g) uv2 (-(α - β) • ((β + 1)⁻¹ ^ 2 • h)) : Mat r)
    (α - β) •
        (((β * (β + 1)⁻¹ ^ 2) • ((x : Mat r)⁻¹ * (h : Mat r)) * Gsum +
          ((β + 1)⁻¹ • 1) * (DGu + β⁻¹ • DGv)) * ((β + 1)⁻¹ • 1) +
        ((β + 1)⁻¹ • 1) * Gsum * ((β * (β + 1)⁻¹ ^ 2) • ((h : Mat r) * (x : Mat r)⁻¹))) =
      (α / β) • DGv := by
  have hf_diff := hf_cd.differentiableOn (by norm_num)
  have hg_diff := hg_cd.differentiableOn (by norm_num)
  let φ : SymMat r → Mat r := fun y ↦ ((β • x + y : SymMat r) : Mat r)⁻¹ * (y : Mat r)
  obtain ⟨Dφ, hφ_at, hDφ⟩ := hasFDerivAt_inv_add_mul_right hβ hx hx
  have hGu_at := hasFDerivAt_symGrad_comp_fst_right hα hβ hf_cd hx hx
  have hGv_at := hasFDerivAt_symGrad_comp_snd_right hα hβ hg_cd hx hx
  have hGsum_at := hGu_at.add (hGv_at.const_smul β⁻¹)
  obtain ⟨L1, hL1, hL1_eq⟩ := hasFDerivAt_conj_sandwich hφ_at hGsum_at
  have hLHS_at := (hL1.const_smul (α - β)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by simp only [Pi.smul_apply, Pi.add_apply]; rfl)
  have hRHS_at :=
    ((hGv_at.const_smul (α / β)).sub_const (symGrad f x : Mat r)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hφt_val (z : SymMat r) :
      (φ z)ᵀ = (z : Mat r) * ((β • x + z : SymMat r) : Mat r)⁻¹ := by
    dsimp only [φ]
    rw [Matrix.transpose_mul, symMat_transpose, Matrix.transpose_nonsing_inv, symMat_transpose]
  have hev_eq := lyapunov_step2_lhs_eq_rhs hα hβ hf_diff hg_diff heq hx φ (fun _ ↦ rfl) hφt_val
  have hd_eq := (hLHS_at.congr_of_eventuallyEq hev_eq.symm).unique hRHS_at
  have hsum : ((β • x + x : SymMat r) : Mat r) = (β + 1) • (x : Mat r) := by
    rw [Submodule.coe_add, Submodule.coe_smul_of_tower]
    conv_lhs => rhs; rw [← one_smul ℝ (x : Mat r)]
    rw [← add_smul]
  have hβ1 : β + 1 ≠ 0 := by positivity
  have hxu := hx.det_pos.ne'.isUnit
  have hφx : φ x = (β + 1)⁻¹ • 1 := by
    dsimp only [φ]
    rw [hsum, mat_smul_inv hx hβ1, smul_mul_assoc, Matrix.nonsing_inv_mul _ hxu]
  have hφtx : (φ x)ᵀ = (β + 1)⁻¹ • 1 := by
    rw [hφx, Matrix.transpose_smul, Matrix.transpose_one]
  have hC_eval : (Matrix.symmetricCongruenceLinearMap
      ((x : Mat r) * ((β • x + x : SymMat r) : Mat r)⁻¹)).toContinuousLinearMap h =
      ((β + 1)⁻¹ ^ 2) • h := by
    apply Subtype.ext
    rw [coe_symCongrCLM_apply, hsum, mat_smul_inv hx hβ1, mul_smul_comm,
      Matrix.mul_nonsing_inv _ hxu, Submodule.coe_smul_of_tower]
    simp only [Matrix.transpose_smul, Matrix.transpose_one, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, smul_smul, sq]
  have hDφx : Dφ h = (β * (β + 1)⁻¹ ^ 2) • ((x : Mat r)⁻¹ * (h : Mat r)) := by
    rw [hDφ h, hsum, mat_smul_inv hx hβ1]
    simp only [smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul _ hxu, Matrix.mul_one, smul_smul, smul_smul]
    congr 1
    ring
  have hDφtx : (Dφ h)ᵀ = (β * (β + 1)⁻¹ ^ 2) • ((h : Mat r) * (x : Mat r)⁻¹) := by
    rw [hDφx, Matrix.transpose_smul, Matrix.transpose_mul, symMat_transpose,
      Matrix.transpose_nonsing_inv, symMat_transpose]
  dsimp only [φ] at hφx hφtx
  have hd_h : (α - β) • L1 h = (α / β) • (fderiv ℝ (symGrad g)
      (TauCeti.symmetricInv (symPsi α β x x).2) (-(α - β) •
        ((Matrix.symmetricCongruenceLinearMap ((x : Mat r) *
          ((β • x + x : SymMat r) : Mat r)⁻¹)).toContinuousLinearMap h)) : Mat r) :=
    DFunLike.congr_fun hd_eq h
  have hL1_eval : L1 h =
      (Dφ h * ((symGrad f (TauCeti.symmetricInv (symPsi α β x x).1) : Mat r) +
          β⁻¹ • (symGrad g (TauCeti.symmetricInv (symPsi α β x x).2) : Mat r)) +
        ((β • x + x : SymMat r) : Mat r)⁻¹ * (x : Mat r) *
          ((fderiv ℝ (symGrad f) (TauCeti.symmetricInv (symPsi α β x x).1)
            (h + (β * (α - β)) • ((Matrix.symmetricCongruenceLinearMap ((x : Mat r) *
              ((β • x + x : SymMat r) : Mat r)⁻¹)).toContinuousLinearMap h)) : Mat r) +
          β⁻¹ • (fderiv ℝ (symGrad g) (TauCeti.symmetricInv (symPsi α β x x).2)
            (-(α - β) • ((Matrix.symmetricCongruenceLinearMap ((x : Mat r) *
              ((β • x + x : SymMat r) : Mat r)⁻¹)).toContinuousLinearMap h)) : Mat r))) *
        (((β • x + x : SymMat r) : Mat r)⁻¹ * (x : Mat r))ᵀ +
      ((β • x + x : SymMat r) : Mat r)⁻¹ * (x : Mat r) *
        ((symGrad f (TauCeti.symmetricInv (symPsi α β x x).1) : Mat r) +
          β⁻¹ • (symGrad g (TauCeti.symmetricInv (symPsi α β x x).2) : Mat r)) *
        (Dφ h)ᵀ := hL1_eq h
  rw [hL1_eval, hC_eval, hφtx, hφx, hDφtx, hDφx] at hd_h
  exact hd_h

/-- Derives the Lyapunov PDE `-2 Df'(x)[h] = f'(x) h x⁻¹ + x⁻¹ h f'(x)` from
`f(u⁻¹) - g(v⁻¹) = g(y) - f(x)` when `0`-homogeneous `f, g` have equal gradients. -/
theorem eq_symGrad_second_step_lyapunov {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α ≠ β) {f g : SymMat r → ℝ} (hf_cd : ContDiffOn ℝ 2 f (posDefCone r))
    (hg_cd : ContDiffOn ℝ 2 g (posDefCone r))
    (hf_scale : ∀ w ∈ posDefCone r, ∀ ρ : ℝ, 0 < ρ → f (ρ • w) = f w)
    (hg_eq_f : ∀ w ∈ posDefCone r, symGrad g w = symGrad f w)
    (heq : ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      f (TauCeti.symmetricInv (symPsi α β x y).1) -
        g (TauCeti.symmetricInv (symPsi α β x y).2) = g y - f x) :
    ∀ x ∈ posDefCone r, ∀ h : SymMat r,
      (-2 : ℝ) • (fderiv ℝ (symGrad f) x h : Matrix (Fin r) (Fin r) ℝ) =
        (symGrad f x : Matrix (Fin r) (Fin r) ℝ) * (h : Matrix (Fin r) (Fin r) ℝ) *
          (x : Matrix (Fin r) (Fin r) ℝ)⁻¹ +
        (x : Matrix (Fin r) (Fin r) ℝ)⁻¹ * (h : Matrix (Fin r) (Fin r) ℝ) *
          (symGrad f x : Matrix (Fin r) (Fin r) ℝ) := by
  have hgrad_scale : ∀ w ∈ posDefCone r, ∀ ρ : ℝ, 0 < ρ → symGrad f (ρ • w) = ρ⁻¹ • symGrad f w :=
    fun w hw ρ hρ ↦ symGrad_smul (fun z hz ↦ hf_scale z hz ρ hρ) hw hρ.ne'
  have hfg_scale : ∀ w ∈ posDefCone r, ∀ ρ : ℝ, 0 < ρ →
      fderiv ℝ (symGrad f) (ρ • w) = (ρ ^ 2)⁻¹ • fderiv ℝ (symGrad f) w :=
    fun w hw ρ hρ ↦ fderiv_symGrad_inv_smul (fun z hz ↦ hgrad_scale z hz ρ hρ) hw hρ.ne' hf_cd
  have hg_fderiv : ∀ w ∈ posDefCone r, fderiv ℝ (symGrad g) w = fderiv ℝ (symGrad f) w := by
    intro w hw
    have hev : symGrad g =ᶠ[𝓝 w] symGrad f := by
      filter_upwards [(TauCeti.isOpen_posDefMatrix r).mem_nhds hw] with z hz using hg_eq_f z hz
    exact hev.fderiv_eq
  intro x hx h
  have hd_h := lyapunov_step2_hd_h hα hβ hf_cd hg_cd heq hx h
  dsimp only at hd_h
  have hu_eq : TauCeti.symmetricInv (symPsi α β x x).1 = ((α + 1) / (β + 1)) • x := by
    simpa using symPsi_fst_inv_smul hα hβ hx zero_lt_one
  have hv_eq : TauCeti.symmetricInv (symPsi α β x x).2 = ((α + 1) / (β + 1)) • x := by
    simpa using symPsi_snd_inv_smul hα hβ hx zero_lt_one
  have hβ1 : β + 1 ≠ 0 := by positivity
  have hα1 : α + 1 ≠ 0 := by positivity
  have huv_mem : ((α + 1) / (β + 1)) • x ∈ posDefCone r :=
    posDefCone_smul hx (div_pos (by positivity) (by positivity))
  have hGu_val : (symGrad f (TauCeti.symmetricInv (symPsi α β x x).1) : Mat r) =
      ((β + 1) / (α + 1)) • (symGrad f x : Mat r) := by
    rw [hu_eq, hgrad_scale x hx _ (div_pos (by positivity) (by positivity)),
      Submodule.coe_smul_of_tower, inv_div]
  have hGv_val : (symGrad g (TauCeti.symmetricInv (symPsi α β x x).2) : Mat r) =
      ((β + 1) / (α + 1)) • (symGrad f x : Mat r) := by
    rw [hv_eq, hg_eq_f _ huv_mem, hgrad_scale x hx _ (div_pos (by positivity) (by positivity)),
      Submodule.coe_smul_of_tower, inv_div]
  have hGsum_val : (symGrad f (TauCeti.symmetricInv (symPsi α β x x).1) : Mat r) +
      β⁻¹ • (symGrad g (TauCeti.symmetricInv (symPsi α β x x).2) : Mat r) =
      (((1 + β⁻¹) * ((β + 1) / (α + 1)))) • (symGrad f x : Mat r) := by
    rw [hGu_val, hGv_val]
    module
  have hdGu_val : (fderiv ℝ (symGrad f) (TauCeti.symmetricInv (symPsi α β x x).1)
      (h + (β * (α - β)) • ((β + 1)⁻¹ ^ 2 • h)) : Mat r) =
      (((β + 1) / (α + 1)) ^ 2 * (1 + β * (α - β) * (β + 1)⁻¹ ^ 2)) •
        (fderiv ℝ (symGrad f) x h : Mat r) := by
    rw [hu_eq, hfg_scale x hx _ (div_pos (by positivity) (by positivity))]
    simp only [FunLike.coe_smul, Pi.smul_apply, map_add, map_smul, Submodule.coe_add,
      Submodule.coe_smul_of_tower, inv_pow, inv_div, smul_smul, div_pow]
    module
  have hdGv_val : (fderiv ℝ (symGrad g) (TauCeti.symmetricInv (symPsi α β x x).2)
      (-(α - β) • ((β + 1)⁻¹ ^ 2 • h)) : Mat r) =
      (((β + 1) / (α + 1)) ^ 2 * (-(α - β) * (β + 1)⁻¹ ^ 2)) •
        (fderiv ℝ (symGrad f) x h : Mat r) := by
    rw [hv_eq, hg_fderiv _ huv_mem, hfg_scale x hx _ (div_pos (by positivity) (by positivity))]
    simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, Submodule.coe_smul_of_tower,
      inv_pow, inv_div, smul_smul, div_pow]
    module
  rw [hGsum_val, hdGu_val, hdGv_val] at hd_h
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, Matrix.mul_one, smul_add, smul_smul] at hd_h
  have hc1 : (α - β) * (β + 1)⁻¹ * (β * (β + 1)⁻¹ ^ 2 * ((1 + β⁻¹) * ((β + 1) / (α + 1)))) =
      (α - β) / ((α + 1) * (β + 1)) := by
    field_simp [hβ.ne', hβ1, hα1]
  have hc2 : (α - β) * (β + 1)⁻¹ * ((β + 1)⁻¹ * ((β + 1) / (α + 1)) ^ 2 *
        (1 + β * (α - β) * (β + 1)⁻¹ ^ 2) +
      (β + 1)⁻¹ * (β⁻¹ * ((β + 1) / (α + 1)) ^ 2 * (-(α - β) * (β + 1)⁻¹ ^ 2))) -
      (α / β) * (((β + 1) / (α + 1)) ^ 2 * (-(α - β) * (β + 1)⁻¹ ^ 2)) =
      2 * (α - β) / ((α + 1) * (β + 1)) := by
    field_simp [hβ.ne', hβ1, hα1]
    ring
  have hstep : ((α - β) / ((α + 1) * (β + 1))) •
        ((x : Mat r)⁻¹ * (h : Mat r) * (symGrad f x : Mat r) +
          (symGrad f x : Mat r) * (h : Mat r) * (x : Mat r)⁻¹) +
      (2 * (α - β) / ((α + 1) * (β + 1))) • (fderiv ℝ (symGrad f) x h : Mat r) = 0 := by
    have h0 := sub_eq_zero.mpr hd_h
    have : ((α - β) * (β + 1)⁻¹ * (β * (β + 1)⁻¹ ^ 2 * ((1 + β⁻¹) * ((β + 1) / (α + 1))))) •
          ((x : Mat r)⁻¹ * (h : Mat r) * (symGrad f x : Mat r) +
            (symGrad f x : Mat r) * (h : Mat r) * (x : Mat r)⁻¹) +
        ((α - β) * (β + 1)⁻¹ * ((β + 1)⁻¹ * ((β + 1) / (α + 1)) ^ 2 *
            (1 + β * (α - β) * (β + 1)⁻¹ ^ 2) +
          (β + 1)⁻¹ * (β⁻¹ * ((β + 1) / (α + 1)) ^ 2 * (-(α - β) * (β + 1)⁻¹ ^ 2))) -
          (α / β) * (((β + 1) / (α + 1)) ^ 2 * (-(α - β) * (β + 1)⁻¹ ^ 2))) •
          (fderiv ℝ (symGrad f) x h : Mat r) = 0 := by
      rw [← h0]
      simp only [Matrix.mul_assoc]
      module
    rw [hc1, hc2] at this
    exact this
  have hαβ_ne : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  have hmult := congrArg (((α + 1) * (β + 1) / (α - β)) • ·) hstep
  simp only [smul_add, smul_smul, smul_zero] at hmult
  have hk1 : (α + 1) * (β + 1) / (α - β) * ((α - β) / ((α + 1) * (β + 1))) = 1 := by
    field_simp [hα1, hβ1, hαβ_ne]
  have hk2 : (α + 1) * (β + 1) / (α - β) * (2 * (α - β) / ((α + 1) * (β + 1))) = 2 := by
    field_simp [hα1, hβ1, hαβ_ne]
  rw [hk1, hk2, one_smul] at hmult
  have hres := congrArg Neg.neg (eq_neg_of_add_eq_zero_right hmult)
  have hres' : (-2 : ℝ) • (fderiv ℝ (symGrad f) x h : Mat r) =
      (symGrad f x : Mat r) * (h : Mat r) * (x : Mat r)⁻¹ +
      (x : Mat r)⁻¹ * (h : Mat r) * (symGrad f x : Mat r) := by
    simpa [neg_smul, add_comm] using hres
  exact hres'

end LyapunovStep2

/-- Identification of the radial determinant-exponent function `l`: `l w = lamTilde` is constant
on `posDefCone r`. -/
theorem identify_l_of_functional_eq {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β)
    {l : SymMat r → ℝ} (hl_cd : ContDiffOn ℝ 2 l (posDefCone r))
    (hl_scale : ∀ w ∈ posDefCone r, ∀ ρ : ℝ, 0 < ρ → l (ρ • w) = l w)
    (hl_eq : ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      l (TauCeti.symmetricInv (symPsi α β x y).1) -
        l (TauCeti.symmetricInv (symPsi α β x y).2) = l y - l x) :
    ∃ lamTilde : ℝ, ∀ w ∈ posDefCone r, l w = lamTilde := by
  have hl_diff : DifferentiableOn ℝ l (posDefCone r) := hl_cd.differentiableOn (by norm_num)
  have hlyap := eq_symGrad_second_step_lyapunov hα hβ hαβ hl_cd hl_cd hl_scale (fun _ _ ↦ rfl) hl_eq
  have htr : ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      ((symGrad l y : Mat r) * (x : Mat r)).trace =
        ((symGrad l x : Mat r) * (x : Mat r) * (y : Mat r)⁻¹ * (x : Mat r)).trace := by
    intro x hx y hy
    let nl : SymMat r → ℝ := fun w ↦ -l w
    have hnl_diff : DifferentiableOn ℝ nl (posDefCone r) := hl_diff.neg
    have hgnl (w : SymMat r) (hw : w ∈ posDefCone r) : symGrad nl w = -symGrad l w := by
      refine (eq_symGrad_of_fderiv_eq_trace fun h ↦ ?_).symm
      have hd :=
        (hl_diff.differentiableAt ((TauCeti.isOpen_posDefMatrix r).mem_nhds hw)).hasFDerivAt.neg
      change fderiv ℝ nl w h = _
      rw [show nl = -l from rfl, hd.fderiv, neg_apply, Submodule.coe_neg,
        Matrix.neg_mul, Matrix.trace_neg, fderiv_eq_trace_symGrad_mul]
    have heq := trace_eq_of_symPsi_diff_eq hα hβ hαβ hl_diff hnl_diff hl_scale
      (fun x' hx' y' hy' ↦ by dsimp only [nl]; linarith [hl_eq x' hx' y' hy']) x hx y hy
    rw [hgnl x hx, Submodule.coe_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul,
      Matrix.trace_neg, neg_neg] at heq
    exact heq
  exact const_of_lyapunov_and_trace_eq hl_cd (fun w hw ↦ hl_scale w hw 2 (by norm_num)) hlyap htr

end Papers.arxiv_2602_12713
