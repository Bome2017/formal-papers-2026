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
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# Identification of Matrix Parameters `a` and `b`

This module formalizes Sections 2.6–2.7 (`\eqref{eq:a}`, lines 503–564) of Letac, Piccioni, and
Wesołowski (`arXiv:2602.12713`), proved under standard Lean axioms:

1. **`identify_a_of_functional_eq`**: using `1`-homogeneity of `a` and the functional equation
   `\eqref{as}`, shows `D(symGrad a) = 0` on `posDefCone r` and concludes `a w = tr(A w)` for a
   symmetric matrix `A : SymMat r`.
2. **`identify_b_of_functional_eq`**: reduces `b` via inversion `w ↦ b (w⁻¹)` to the case of `a`,
   concluding `b w = tr(B w⁻¹)` for a symmetric matrix `B : SymMat r`.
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

/-! ### Section 2.6: Identification of `a` (`\eqref{eq:a}`, lines 503–554) -/

section IdentificationA

open scoped Matrix.Norms.Frobenius

private lemma eq_symGrad_first_step_deriv_y {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f g : SymMat r → ℝ}
    (hf_cd : ContDiffOn ℝ 2 f (posDefCone r)) (hg_cd : ContDiffOn ℝ 2 g (posDefCone r))
    (c₁ c₂ : ℝ) {x y₀ : SymMat r} (hx : x ∈ posDefCone r) (hy₀ : y₀ ∈ posDefCone r)
    (heq_const : ∀ y ∈ posDefCone r,
      (α - β) • (c₁ • ((((β • x + y : SymMat r) : Mat r)⁻¹ * (y : Mat r)) *
          (symGrad f (TauCeti.symmetricInv (symPsi α β x y).1) : Mat r) *
          ((y : Mat r) * ((β • x + y : SymMat r) : Mat r)⁻¹))) +
      (c₂ * (α / β)) • (symGrad g (TauCeti.symmetricInv (symPsi α β x y).2) : Mat r) -
      (c₂ * ((α - β) / β)) • ((((β • x + y : SymMat r) : Mat r)⁻¹ * (y : Mat r)) *
          (symGrad g (TauCeti.symmetricInv (symPsi α β x y).2) : Mat r) *
          ((y : Mat r) * ((β • x + y : SymMat r) : Mat r)⁻¹)) =
      (α - β) • (c₁ • ((((β • x + y₀ : SymMat r) : Mat r)⁻¹ * (y₀ : Mat r)) *
          (symGrad f (TauCeti.symmetricInv (symPsi α β x y₀).1) : Mat r) *
          ((y₀ : Mat r) * ((β • x + y₀ : SymMat r) : Mat r)⁻¹))) +
      (c₂ * (α / β)) • (symGrad g (TauCeti.symmetricInv (symPsi α β x y₀).2) : Mat r) -
      (c₂ * ((α - β) / β)) • ((((β • x + y₀ : SymMat r) : Mat r)⁻¹ * (y₀ : Mat r)) *
          (symGrad g (TauCeti.symmetricInv (symPsi α β x y₀).2) : Mat r) *
          ((y₀ : Mat r) * ((β • x + y₀ : SymMat r) : Mat r)⁻¹)))
    (hmatch :
      ((α - β) * c₁) • (symGrad f (TauCeti.symmetricInv (symPsi α β x y₀).1) : Mat r) =
      (c₂ * ((α - β) / β)) •
        (symGrad g (TauCeti.symmetricInv (symPsi α β x y₀).2) : Mat r)) :
    ∀ h : SymMat r,
      (α - β) • (c₁ • ((((β • x + y₀ : SymMat r) : Mat r)⁻¹ * (y₀ : Mat r)) *
          (fderiv ℝ (symGrad f) (TauCeti.symmetricInv (symPsi α β x y₀).1)
            (h + (β * (α - β)) • (Matrix.symmetricCongruenceLinearMap
              ((x : Mat r) * ((β • x + y₀ : SymMat r) : Mat r)⁻¹)).toContinuousLinearMap h) :
            Mat r) * ((y₀ : Mat r) * ((β • x + y₀ : SymMat r) : Mat r)⁻¹))) +
      (c₂ * (α / β)) • (fderiv ℝ (symGrad g) (TauCeti.symmetricInv (symPsi α β x y₀).2)
        (-(α - β) • (Matrix.symmetricCongruenceLinearMap
          ((x : Mat r) * ((β • x + y₀ : SymMat r) : Mat r)⁻¹)).toContinuousLinearMap h) : Mat r) -
      (c₂ * ((α - β) / β)) • ((((β • x + y₀ : SymMat r) : Mat r)⁻¹ * (y₀ : Mat r)) *
          (fderiv ℝ (symGrad g) (TauCeti.symmetricInv (symPsi α β x y₀).2)
            (-(α - β) • (Matrix.symmetricCongruenceLinearMap
              ((x : Mat r) * ((β • x + y₀ : SymMat r) : Mat r)⁻¹)).toContinuousLinearMap h) :
            Mat r) * ((y₀ : Mat r) * ((β • x + y₀ : SymMat r) : Mat r)⁻¹)) = 0 := by
  let Z₀ : Mat r := ((β • x + y₀ : SymMat r) : Mat r)⁻¹
  let φ : SymMat r → Mat r := fun y ↦ ((β • x + y : SymMat r) : Mat r)⁻¹ * (y : Mat r)
  obtain ⟨Dφ, hφ_at, _⟩ := hasFDerivAt_inv_add_mul_right hβ hx hy₀
  have hGu_at := hasFDerivAt_symGrad_comp_fst_right hα hβ hf_cd hx hy₀
  have hGv_at := hasFDerivAt_symGrad_comp_snd_right hα hβ hg_cd hx hy₀
  obtain ⟨L1, hL1, hL1_eq⟩ := hasFDerivAt_conj_sandwich hφ_at hGu_at
  obtain ⟨L3, hL3, hL3_eq⟩ := hasFDerivAt_conj_sandwich hφ_at hGv_at
  have hLHS_at := ((hL1.const_smul c₁).const_smul (α - β)).add
    (hGv_at.const_smul (c₂ * (α / β))) |>.sub (hL3.const_smul (c₂ * ((α - β) / β)))
  have hφt_val (z : SymMat r) :
      (φ z)ᵀ = (z : Mat r) * ((β • x + z : SymMat r) : Mat r)⁻¹ := by
    dsimp only [φ]
    rw [Matrix.transpose_mul, symMat_transpose, Matrix.transpose_nonsing_inv, symMat_transpose]
  have hev_eq : (fun y : SymMat r ↦
      (α - β) • (c₁ • (φ y * (symGrad f (TauCeti.symmetricInv (symPsi α β x y).1) : Mat r) *
        (φ y)ᵀ)) +
      (c₂ * (α / β)) • (symGrad g (TauCeti.symmetricInv (symPsi α β x y).2) : Mat r) -
      (c₂ * ((α - β) / β)) •
        (φ y * (symGrad g (TauCeti.symmetricInv (symPsi α β x y).2) : Mat r) *
          (φ y)ᵀ)) =ᶠ[𝓝 y₀] (fun _ : SymMat r ↦
      (α - β) • (c₁ • (φ y₀ * (symGrad f (TauCeti.symmetricInv (symPsi α β x y₀).1) : Mat r) *
        (φ y₀)ᵀ)) +
      (c₂ * (α / β)) • (symGrad g (TauCeti.symmetricInv (symPsi α β x y₀).2) : Mat r) -
      (c₂ * ((α - β) / β)) •
        (φ y₀ * (symGrad g (TauCeti.symmetricInv (symPsi α β x y₀).2) :
          Mat r) * (φ y₀)ᵀ)) := by
    filter_upwards [(TauCeti.isOpen_posDefMatrix r).mem_nhds hy₀] with y hy
    simp only [hφt_val]
    exact heq_const y hy
  have hderiv_zero :=
    (hLHS_at.congr_of_eventuallyEq hev_eq.symm).unique (hasFDerivAt_const _ y₀)
  intro h
  let Gu₀ : Mat r := (symGrad f (TauCeti.symmetricInv (symPsi α β x y₀).1) : Mat r)
  let Gv₀ : Mat r := (symGrad g (TauCeti.symmetricInv (symPsi α β x y₀).2) : Mat r)
  let dir1 : SymMat r := h + (β * (α - β)) • (Matrix.symmetricCongruenceLinearMap
    ((x : Mat r) * Z₀)).toContinuousLinearMap h
  let dir2 : SymMat r := -(α - β) • (Matrix.symmetricCongruenceLinearMap
    ((x : Mat r) * Z₀)).toContinuousLinearMap h
  let dGu : Mat r :=
    (fderiv ℝ (symGrad f) (TauCeti.symmetricInv (symPsi α β x y₀).1) dir1 : Mat r)
  let dGv : Mat r :=
    (fderiv ℝ (symGrad g) (TauCeti.symmetricInv (symPsi α β x y₀).2) dir2 : Mat r)
  have hev0 :
      (α - β) • (c₁ • ((Dφ h * Gu₀ + φ y₀ * dGu) * (φ y₀)ᵀ + φ y₀ * Gu₀ * (Dφ h)ᵀ)) +
      (c₂ * (α / β)) • dGv -
      (c₂ * ((α - β) / β)) •
        ((Dφ h * Gv₀ + φ y₀ * dGv) * (φ y₀)ᵀ + φ y₀ * Gv₀ * (Dφ h)ᵀ) =
      0 := by
    have h0 := DFunLike.congr_fun hderiv_zero h
    change (α - β) • (c₁ • L1 h) + (c₂ * (α / β)) • dGv - (c₂ * ((α - β) / β)) • L3 h = 0 at h0
    rw [hL1_eq h, hL3_eq h] at h0
    exact h0
  have hGu_eq_Gv : ((α - β) * c₁) • Gu₀ = (c₂ * ((α - β) / β)) • Gv₀ := hmatch
  have hcancel1 : (α - β) • (c₁ • (Dφ h * Gu₀ * (φ y₀)ᵀ)) =
      (c₂ * ((α - β) / β)) • (Dφ h * Gv₀ * (φ y₀)ᵀ) := by
    rw [smul_smul]
    calc ((α - β) * c₁) • (Dφ h * Gu₀ * (φ y₀)ᵀ)
        = Dφ h * (((α - β) * c₁) • Gu₀) * (φ y₀)ᵀ := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = Dφ h * ((c₂ * ((α - β) / β)) • Gv₀) * (φ y₀)ᵀ := by rw [hGu_eq_Gv]
      _ = (c₂ * ((α - β) / β)) • (Dφ h * Gv₀ * (φ y₀)ᵀ) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hcancel2 : (α - β) • (c₁ • (φ y₀ * Gu₀ * (Dφ h)ᵀ)) =
      (c₂ * ((α - β) / β)) • (φ y₀ * Gv₀ * (Dφ h)ᵀ) := by
    rw [smul_smul]
    calc ((α - β) * c₁) • (φ y₀ * Gu₀ * (Dφ h)ᵀ)
        = φ y₀ * (((α - β) * c₁) • Gu₀) * (Dφ h)ᵀ := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = φ y₀ * ((c₂ * ((α - β) / β)) • Gv₀) * (Dφ h)ᵀ := by rw [hGu_eq_Gv]
      _ = (c₂ * ((α - β) / β)) • (φ y₀ * Gv₀ * (Dφ h)ᵀ) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [← hφt_val y₀]
  change (α - β) • (c₁ • (φ y₀ * dGu * (φ y₀)ᵀ)) + (c₂ * (α / β)) • dGv -
      (c₂ * ((α - β) / β)) • (φ y₀ * dGv * (φ y₀)ᵀ) = 0
  simp only [Matrix.add_mul, smul_add] at hev0
  rw [← hev0, hcancel1, hcancel2]
  abel

private lemma fderiv_symGrad_a_eq_zero {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β)
    {a : SymMat r → ℝ} (ha_cd : ContDiffOn ℝ 2 a (posDefCone r))
    (ha_scale : ∀ w ∈ posDefCone r, ∀ ρ : ℝ, 0 < ρ → a (ρ • w) = ρ * a w)
    (has : ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      a (TauCeti.symmetricInv (symPsi α β x y).1) +
        β * a (TauCeti.symmetricInv (symPsi α β x y).2) = α * a x + a y) :
    ∀ x ∈ posDefCone r, fderiv ℝ (symGrad a) x = 0 := by
  have ha_diff : DifferentiableOn ℝ a (posDefCone r) := ha_cd.differentiableOn (by norm_num)
  have hgrad_homog : ∀ w ∈ posDefCone r, ∀ ρ : ℝ, 0 < ρ → symGrad a (ρ • w) = symGrad a w :=
    fun w hw ρ hρ ↦ symGrad_homog_one (fun z hz ↦ ha_scale z hz ρ hρ) hw hρ.ne' ha_diff
  have hfg_homog : ∀ w ∈ posDefCone r, ∀ ρ : ℝ, 0 < ρ →
      fderiv ℝ (symGrad a) (ρ • w) = ρ⁻¹ • fderiv ℝ (symGrad a) w :=
    fun w hw ρ hρ ↦ fderiv_symGrad_smul (fun z hz ↦ hgrad_homog z hz ρ hρ) hw hρ.ne'
  intro x hx
  let ρ : ℝ := α + β + 1
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hρ2_ne : ρ ^ 2 - α * β ≠ 0 := by dsimp [ρ]; nlinarith
  let y₀ : SymMat r := ρ • x
  have hy₀ := posDefCone_smul hx hρ_pos
  have huinv_eq := symPsi_fst_inv_smul hα hβ hx hρ_pos
  have hvinv_eq := symPsi_snd_inv_smul hα hβ hx hρ_pos
  have hmatch :
      ((α - β) * 1) • (symGrad a (TauCeti.symmetricInv (symPsi α β x y₀).1) : Mat r) =
      (β * ((α - β) / β)) •
        (symGrad a (TauCeti.symmetricInv (symPsi α β x y₀).2) : Mat r) := by
    rw [huinv_eq, hvinv_eq, hgrad_homog x hx _ (by positivity),
      hgrad_homog x hx _ (by positivity), mul_one, mul_div_cancel₀ _ hβ.ne']
  have heq_const : ∀ y ∈ posDefCone r,
      (α - β) • ((1 : ℝ) • ((((β • x + y : SymMat r) : Mat r)⁻¹ * (y : Mat r)) *
          (symGrad a (TauCeti.symmetricInv (symPsi α β x y).1) : Mat r) *
          ((y : Mat r) * ((β • x + y : SymMat r) : Mat r)⁻¹))) +
      (β * (α / β)) • (symGrad a (TauCeti.symmetricInv (symPsi α β x y).2) : Mat r) -
      (β * ((α - β) / β)) • ((((β • x + y : SymMat r) : Mat r)⁻¹ * (y : Mat r)) *
          (symGrad a (TauCeti.symmetricInv (symPsi α β x y).2) : Mat r) *
          ((y : Mat r) * ((β • x + y : SymMat r) : Mat r)⁻¹)) =
      (α - β) • ((1 : ℝ) • ((((β • x + y₀ : SymMat r) : Mat r)⁻¹ * (y₀ : Mat r)) *
          (symGrad a (TauCeti.symmetricInv (symPsi α β x y₀).1) : Mat r) *
          ((y₀ : Mat r) * ((β • x + y₀ : SymMat r) : Mat r)⁻¹))) +
      (β * (α / β)) • (symGrad a (TauCeti.symmetricInv (symPsi α β x y₀).2) : Mat r) -
      (β * ((α - β) / β)) • ((((β • x + y₀ : SymMat r) : Mat r)⁻¹ * (y₀ : Mat r)) *
          (symGrad a (TauCeti.symmetricInv (symPsi α β x y₀).2) : Mat r) *
          ((y₀ : Mat r) * ((β • x + y₀ : SymMat r) : Mat r)⁻¹)) := fun y hy ↦ by
    have h1 := eq_symGrad_add_of_symPsi_inv_eq hα hβ ha_diff ha_diff ha_diff 1 β α
      (fun x' hx' y' hy' ↦ by simpa using has x' hx' y' hy') hx hy
    have h2 := eq_symGrad_add_of_symPsi_inv_eq hα hβ ha_diff ha_diff ha_diff 1 β α
      (fun x' hx' y' hy' ↦ by simpa using has x' hx' y' hy') hx hy₀
    simp only [Matrix.mul_assoc] at h1 h2 ⊢
    rw [h1, h2]
  have hstep := eq_symGrad_first_step_deriv_y hα hβ ha_cd ha_cd 1 β hx hy₀ heq_const hmatch
  have hβρ : β + ρ ≠ 0 := (add_pos hβ hρ_pos).ne'
  have hsum : ((β • x + y₀ : SymMat r) : Mat r) = (β + ρ) • (x : Mat r) := by
    dsimp only [y₀]
    rw [Submodule.coe_add, Submodule.coe_smul_of_tower,
      Submodule.coe_smul_of_tower, ← add_smul]
  have h_zy_eval : ((β • x + y₀ : SymMat r) : Mat r)⁻¹ * (y₀ : Mat r) = (ρ / (β + ρ)) • 1 := by
    rw [hsum, mat_smul_inv hx hβρ]
    dsimp only [y₀]
    rw [Submodule.coe_smul_of_tower, smul_mul_assoc, mul_smul_comm,
      Matrix.nonsing_inv_mul _ hx.det_pos.ne'.isUnit, smul_smul, div_eq_inv_mul, mul_comm]
  have h_yz_eval : (y₀ : Mat r) * ((β • x + y₀ : SymMat r) : Mat r)⁻¹ = (ρ / (β + ρ)) • 1 := by
    rw [hsum, mat_smul_inv hx hβρ]
    dsimp only [y₀]
    rw [Submodule.coe_smul_of_tower, smul_mul_assoc, mul_smul_comm,
      Matrix.mul_nonsing_inv _ hx.det_pos.ne'.isUnit, smul_smul, div_eq_inv_mul, mul_comm]
  have hC_eval (h : SymMat r) : (Matrix.symmetricCongruenceLinearMap
      ((x : Mat r) * ((β • x + y₀ : SymMat r) : Mat r)⁻¹)).toContinuousLinearMap h =
      ((β + ρ)⁻¹ ^ 2) • h := by
    apply Subtype.ext
    rw [coe_symCongrCLM_apply, hsum, mat_smul_inv hx hβρ, mul_smul_comm,
      Matrix.mul_nonsing_inv _ hx.det_pos.ne'.isUnit, Submodule.coe_smul_of_tower]
    simp only [Matrix.transpose_smul, Matrix.transpose_one, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, smul_smul, sq]
  ext h : 1
  have hstep_h := hstep h
  rw [h_zy_eval, h_yz_eval, hC_eval h, huinv_eq, hvinv_eq,
    hfg_homog x hx _ (by positivity), hfg_homog x hx _ (by positivity)] at hstep_h
  simp only [FunLike.coe_smul, Pi.smul_apply, map_add, map_smul, Submodule.coe_add,
    Submodule.coe_smul_of_tower, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_add, smul_smul] at hstep_h
  have hcomb : (((α - β) * 1 * (ρ / (β + ρ)) * (ρ / (β + ρ)) * (ρ * (α + ρ) / (β + ρ))⁻¹ *
        (1 + β * (α - β) * (β + ρ)⁻¹ ^ 2)) +
      (β * (α / β) * ((α + ρ) / (β + ρ))⁻¹ * (-(α - β) * (β + ρ)⁻¹ ^ 2)) -
      (β * ((α - β) / β) * (ρ / (β + ρ)) * (ρ / (β + ρ)) * ((α + ρ) / (β + ρ))⁻¹ *
        (-(α - β) * (β + ρ)⁻¹ ^ 2))) • (fderiv ℝ (symGrad a) x h : Mat r) = 0 := by
    rw [← hstep_h]
    module
  have hαρ : α + ρ ≠ 0 := (add_pos hα hρ_pos).ne'
  have hcoeff_eq : (((α - β) * 1 * (ρ / (β + ρ)) * (ρ / (β + ρ)) * (ρ * (α + ρ) / (β + ρ))⁻¹ *
        (1 + β * (α - β) * (β + ρ)⁻¹ ^ 2)) +
      (β * (α / β) * ((α + ρ) / (β + ρ))⁻¹ * (-(α - β) * (β + ρ)⁻¹ ^ 2)) -
      (β * ((α - β) / β) * (ρ / (β + ρ)) * (ρ / (β + ρ)) * ((α + ρ) / (β + ρ))⁻¹ *
        (-(α - β) * (β + ρ)⁻¹ ^ 2))) =
      ((α - β) * (ρ ^ 2 - α * β)) / ((β + ρ) ^ 2 * (α + ρ)) := by
    field_simp [hβ.ne', hβρ, hρ_pos.ne', hαρ]
    ring
  rw [hcoeff_eq] at hcomb
  have hcoeff_ne : ((α - β) * (ρ ^ 2 - α * β)) / ((β + ρ) ^ 2 * (α + ρ)) ≠ 0 :=
    div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hαβ) hρ2_ne)
      (mul_ne_zero (pow_ne_zero 2 hβρ) hαρ)
  exact Subtype.ext ((smul_eq_zero_iff_right hcoeff_ne).mp hcomb)

end IdentificationA

/-- Identification of `a` as a linear trace functional:
`a w = ((A : Matrix (Fin r) (Fin r) ℝ) * (w : Matrix (Fin r) (Fin r) ℝ)).trace` for some
`A : SymMat r`. -/
theorem identify_a_of_functional_eq {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β)
    {a : SymMat r → ℝ} (ha_cd : ContDiffOn ℝ 2 a (posDefCone r))
    (ha_scale : ∀ w ∈ posDefCone r, ∀ ρ : ℝ, 0 < ρ → a (ρ • w) = ρ * a w)
    (has : ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      a (TauCeti.symmetricInv (symPsi α β x y).1) +
        β * a (TauCeti.symmetricInv (symPsi α β x y).2) = α * a x + a y) :
    ∃ A : SymMat r, ∀ w ∈ posDefCone r,
      a w = ((A : Matrix (Fin r) (Fin r) ℝ) * (w : Matrix (Fin r) (Fin r) ℝ)).trace := by
  have hdiff := ha_cd.differentiableOn (by norm_num)
  have hzero := fderiv_symGrad_a_eq_zero hα hβ hαβ ha_cd ha_scale has
  have hconst := is_const_on_posDefCone_of_fderiv_eq_zero (differentiableOn_symGrad ha_cd) hzero
  exact ⟨symGrad a (symOne r), symMat_eq_trace_of_symGrad_const hdiff hconst ha_scale⟩

/-! ### Section 2.7: Identification of `b` (lines 556–564) -/

/-- Identification of `b` as an inverse-trace functional:
`b w = ((B : Matrix (Fin r) (Fin r) ℝ) * (w : Matrix (Fin r) (Fin r) ℝ)⁻¹).trace` for some
`B : SymMat r`. -/
theorem identify_b_of_functional_eq {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β)
    {b : SymMat r → ℝ} (hb_cd : ContDiffOn ℝ 2 b (posDefCone r))
    (hb_scale : ∀ w ∈ posDefCone r, ∀ ρ : ℝ, 0 < ρ → b (ρ • w) = ρ⁻¹ * b w)
    (hbs : ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      α * b (TauCeti.symmetricInv (symPsi α β x y).1) +
        b (TauCeti.symmetricInv (symPsi α β x y).2) = b x + β * b y) :
    ∃ B : SymMat r, ∀ w ∈ posDefCone r,
      b w = ((B : Matrix (Fin r) (Fin r) ℝ) * (w : Matrix (Fin r) (Fin r) ℝ)⁻¹).trace := by
  let bt : SymMat r → ℝ := fun w ↦ b (TauCeti.symmetricInv w)
  have hbt_cd : ContDiffOn ℝ 2 bt (posDefCone r) :=
    hb_cd.comp (contDiffOn_symmetricInv r) fun _ hw ↦ symmetricInv_mem_posDefCone hw
  have hbt_scale : ∀ w ∈ posDefCone r, ∀ ρ : ℝ, 0 < ρ → bt (ρ • w) = ρ * bt w := by
    intro w hw ρ hρ
    dsimp only [bt]
    rw [symmetricInv_smul hw hρ,
      hb_scale _ (symmetricInv_mem_posDefCone hw) ρ⁻¹ (inv_pos.mpr hρ), inv_inv]
  have hbt_as : ∀ u ∈ posDefCone r, ∀ v ∈ posDefCone r,
      bt (TauCeti.symmetricInv (symPsi α β u v).1) +
        β * bt (TauCeti.symmetricInv (symPsi α β u v).2) = α * bt u + bt v := by
    intro u hu v hv
    let p := symPsi α β u v
    have hp : p.1 ∈ posDefCone r ∧ p.2 ∈ posDefCone r := symPsi_mem_posDefCone hu hv hα.le hβ.le
    have hinv_uv : symPsi α β p.1 p.2 = (u, v) := symPsi_involutive hu hv hα.le hβ.le
    have hbs_p := hbs p.1 hp.1 p.2 hp.2
    rw [hinv_uv] at hbs_p
    dsimp only [bt]
    rw [TauCeti.symmetricInv_symmetricInv hp.1.det_pos.ne',
      TauCeti.symmetricInv_symmetricInv hp.2.det_pos.ne']
    linarith
  obtain ⟨B, hB⟩ := identify_a_of_functional_eq hα hβ hαβ hbt_cd hbt_scale hbt_as
  refine ⟨B, fun w hw ↦ ?_⟩
  have hBw := hB (TauCeti.symmetricInv w) (symmetricInv_mem_posDefCone hw)
  dsimp only [bt] at hBw
  rw [TauCeti.symmetricInv_symmetricInv hw.det_pos.ne', TauCeti.coe_symmetricInv] at hBw
  exact hBw

end Papers.arxiv_2602_12713
