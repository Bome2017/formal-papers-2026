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
public import Papers.arxiv_2602_12713.MatrixFunctionalEq.IdentifyAB
public import Papers.arxiv_2602_12713.MatrixFunctionalEq.LyapunovAndLambda
public import Papers.arxiv_2602_12713.MatrixFunctionalEq.MatrixDerivatives
public import Papers.arxiv_2602_12713.MatrixFunctionalEq.ScalingAndSeparation

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Identification of `cU, cV, cX, cY` and Full Matrix GIG Functional Equation Solver

This module formalizes Section 2.9 (`\eqref{FFFF}`–`\eqref{trF}`, lines 673–733) and the
combined matrix functional-equation solver (Sections 2.3–2.9) of Letac, Piccioni, and Wesołowski
(`arXiv:2602.12713`), proved under standard Lean axioms:

1. **`identify_c_of_functional_eq`**: subtracts `± (lamTilde / r) * log det w` to reduce to
   `0`-homogeneous `FU, FV, FX, FY`, separates variables via `t → 0⁺`, proves `FU' = -FV'`
   along `y = x`, and invokes the Lyapunov + trace solver `const_of_lyapunov_and_trace_eq` to
   show `FU, FV, FX, FY` are constant on `posDefCone r`.
2. **`solve_matrix_gig_functional_eqs`**: combines Sections 2.3–2.9 to recover `lam : ℝ`,
   symmetric `A, B : SymMat r`, and constants `γU, γV, γX, γY` giving the matrix GIG
   log-density formulas on `posDefCone r`.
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

/-! ### Section 2.9: Identification of `cU, cV, cX, cY` (lines 673–733) -/

private lemma contDiffOn_symLogDet (r : ℕ) :
    ContDiffOn ℝ 2 (fun w : SymMat r ↦ Real.log (w : Mat r).det) (posDefCone r) := by
  have hdet : ContDiff ℝ 2 (fun w : SymMat r ↦ (w : Mat r).det) :=
    ContDiff.matrix_det fun i j ↦
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin r) j).comp
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin r) i).comp (SymMat r).subtypeL)).contDiff
  intro w hw
  exact ((Real.contDiffAt_log.mpr hw.det_pos.ne').comp w hdet.contDiffAt).contDiffWithinAt

private lemma log_det_smul {r : ℕ} {w : SymMat r} (hw : w ∈ posDefCone r) {ρ : ℝ} (hρ : 0 < ρ) :
    Real.log ((ρ • w : SymMat r) : Mat r).det =
      (r : ℝ) * Real.log ρ + Real.log (w : Mat r).det := by
  rw [Submodule.coe_smul_of_tower, Matrix.det_smul, Fintype.card_fin,
    Real.log_mul (pow_pos hρ r).ne' hw.det_pos.ne', Real.log_pow]

/-- Identification of `cU, cV, cX, cY`: under scaling laws `cW (ρ • w) = cW w ± lamTilde * log ρ`,
each `cW w` equals `± (lamTilde / r) * log det w + γW`. -/
theorem identify_c_of_functional_eq {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β)
    {cU cV cX cY : SymMat r → ℝ} {lamTilde : ℝ}
    (hcU_cd : ContDiffOn ℝ 2 cU (posDefCone r)) (hcV_cd : ContDiffOn ℝ 2 cV (posDefCone r))
    (hcX_cd : ContDiffOn ℝ 2 cX (posDefCone r)) (hcY_cd : ContDiffOn ℝ 2 cY (posDefCone r))
    (hcU_scale : ∀ w ∈ posDefCone r, ∀ ρ : ℝ, 0 < ρ → cU (ρ • w) = cU w + lamTilde * Real.log ρ)
    (hcV_scale : ∀ w ∈ posDefCone r, ∀ ρ : ℝ, 0 < ρ → cV (ρ • w) = cV w - lamTilde * Real.log ρ)
    (hcX_scale : ∀ w ∈ posDefCone r, ∀ ρ : ℝ, 0 < ρ → cX (ρ • w) = cX w - lamTilde * Real.log ρ)
    (hcY_scale : ∀ w ∈ posDefCone r, ∀ ρ : ℝ, 0 < ρ → cY (ρ • w) = cY w + lamTilde * Real.log ρ)
    (hc_eq : ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      cU (TauCeti.symmetricInv (symPsi α β x y).1) +
        cV (TauCeti.symmetricInv (symPsi α β x y).2) = cX x + cY y) :
    ∃ γU γV γX γY : ℝ,
      (∀ w ∈ posDefCone r,
        cU w = (lamTilde / (r : ℝ)) * Real.log (w : Matrix (Fin r) (Fin r) ℝ).det + γU) ∧
      (∀ w ∈ posDefCone r,
        cV w = -(lamTilde / (r : ℝ)) * Real.log (w : Matrix (Fin r) (Fin r) ℝ).det + γV) ∧
      (∀ w ∈ posDefCone r,
        cX w = -(lamTilde / (r : ℝ)) * Real.log (w : Matrix (Fin r) (Fin r) ℝ).det + γX) ∧
      (∀ w ∈ posDefCone r,
        cY w = (lamTilde / (r : ℝ)) * Real.log (w : Matrix (Fin r) (Fin r) ℝ).det + γY) := by
  by_cases hr : r = 0
  · subst hr
    refine ⟨cU (symOne 0), cV (symOne 0), cX (symOne 0), cY (symOne 0), ?_, ?_, ?_, ?_⟩
    all_goals intro w _; rw [Subsingleton.elim w (symOne 0)]; simp
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  let k : ℝ := lamTilde / (r : ℝ)
  have hkr : lamTilde = k * (r : ℝ) := by dsimp [k]; field_simp [hr_ne]
  let FU : SymMat r → ℝ := fun w ↦ cU w - k * Real.log (w : Mat r).det
  let FV : SymMat r → ℝ := fun w ↦ cV w + k * Real.log (w : Mat r).det
  let FX : SymMat r → ℝ := fun w ↦ cX w + k * Real.log (w : Mat r).det
  let FY : SymMat r → ℝ := fun w ↦ cY w - k * Real.log (w : Mat r).det
  have hlog_cd := contDiffOn_symLogDet r
  have hFU_cd : ContDiffOn ℝ 2 FU (posDefCone r) := hcU_cd.sub (hlog_cd.const_smul k)
  have hFV_cd : ContDiffOn ℝ 2 FV (posDefCone r) := hcV_cd.add (hlog_cd.const_smul k)
  have hFX_cd : ContDiffOn ℝ 2 FX (posDefCone r) := hcX_cd.add (hlog_cd.const_smul k)
  have hFY_cd : ContDiffOn ℝ 2 FY (posDefCone r) := hcY_cd.sub (hlog_cd.const_smul k)
  have hFU_diff := hFU_cd.differentiableOn (by norm_num)
  have hFV_diff := hFV_cd.differentiableOn (by norm_num)
  have hFX_diff := hFX_cd.differentiableOn (by norm_num)
  have hFY_diff := hFY_cd.differentiableOn (by norm_num)
  have hFU_scale : ∀ w ∈ posDefCone r, ∀ ρ : ℝ, 0 < ρ → FU (ρ • w) = FU w := fun w hw ρ hρ ↦ by
    dsimp only [FU]; rw [hcU_scale w hw ρ hρ, log_det_smul hw hρ, hkr]; ring
  have hFV_scale : ∀ w ∈ posDefCone r, ∀ ρ : ℝ, 0 < ρ → FV (ρ • w) = FV w := fun w hw ρ hρ ↦ by
    dsimp only [FV]; rw [hcV_scale w hw ρ hρ, log_det_smul hw hρ, hkr]; ring
  have hFX_scale : ∀ w ∈ posDefCone r, ∀ ρ : ℝ, 0 < ρ → FX (ρ • w) = FX w := fun w hw ρ hρ ↦ by
    dsimp only [FX]; rw [hcX_scale w hw ρ hρ, log_det_smul hw hρ, hkr]; ring
  have hFY_scale : ∀ w ∈ posDefCone r, ∀ ρ : ℝ, 0 < ρ → FY (ρ • w) = FY w := fun w hw ρ hρ ↦ by
    dsimp only [FY]; rw [hcY_scale w hw ρ hρ, log_det_smul hw hρ, hkr]; ring
  have hF_eq : ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      FU (TauCeti.symmetricInv (symPsi α β x y).1) +
        FV (TauCeti.symmetricInv (symPsi α β x y).2) = FX x + FY y := by
    intro x hx y hy
    have hdet : ((symPsi α β x y).1 : Mat r).det * (y : Mat r).det =
        ((symPsi α β x y).2 : Mat r).det * (x : Mat r).det := by
      rw [coe_symPsi_fst hx hy hα.le hβ.le, coe_symPsi_snd hx hy hα.le hβ.le]
      exact det_psiMap_mul hx hy
    have huv := symPsi_mem_posDefCone hx hy hα.le hβ.le
    have hlog_det : Real.log (TauCeti.symmetricInv (symPsi α β x y).1 : Mat r).det -
          Real.log (TauCeti.symmetricInv (symPsi α β x y).2 : Mat r).det =
        Real.log (y : Mat r).det - Real.log (x : Mat r).det := by
      rw [TauCeti.coe_symmetricInv, TauCeti.coe_symmetricInv, Matrix.det_nonsing_inv,
        Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Ring.inverse_eq_inv,
        Real.log_inv, Real.log_inv]
      have hld := congrArg Real.log hdet
      rw [Real.log_mul huv.1.det_pos.ne' hy.det_pos.ne',
        Real.log_mul huv.2.det_pos.ne' hx.det_pos.ne'] at hld
      linarith
    dsimp only [FU, FV, FX, FY]
    have h0 := hc_eq x hx y hy
    calc cU (TauCeti.symmetricInv (symPsi α β x y).1) -
          k * Real.log (TauCeti.symmetricInv (symPsi α β x y).1 : Mat r).det +
          (cV (TauCeti.symmetricInv (symPsi α β x y).2) +
            k * Real.log (TauCeti.symmetricInv (symPsi α β x y).2 : Mat r).det)
        = (cU (TauCeti.symmetricInv (symPsi α β x y).1) +
            cV (TauCeti.symmetricInv (symPsi α β x y).2)) -
          k * (Real.log (TauCeti.symmetricInv (symPsi α β x y).1 : Mat r).det -
            Real.log (TauCeti.symmetricInv (symPsi α β x y).2 : Mat r).det) := by ring
      _ = (cX x + cY y) - k * (Real.log (y : Mat r).det - Real.log (x : Mat r).det) := by
            rw [h0, hlog_det]
      _ = (cX x + k * Real.log (x : Mat r).det) + (cY y - k * Real.log (y : Mat r).det) := by ring
  have hsep : ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r, FU y + FV x = FX x + FY y := by
    intro x hx y hy
    let u₀ := (α / β) • y
    let v₀ := (α / β) • x
    have hu₀_mem : u₀ ∈ posDefCone r := posDefCone_smul hy (div_pos hα hβ)
    have hv₀_mem : v₀ ∈ posDefCone r := posDefCone_smul hx (div_pos hα hβ)
    let g₁ : ℝ → SymMat r := fun t ↦ t⁻¹ • TauCeti.symmetricInv (symPsi α β x (t • y)).1
    let g₂ : ℝ → SymMat r := fun t ↦ TauCeti.symmetricInv (symPsi α β x (t • y)).2
    have hinv_lim : Tendsto (fun t : ℝ ↦ ((β • (x : Mat r) + t • (y : Mat r))⁻¹)) (𝓝[>] (0 : ℝ))
        (𝓝 (β • (x : Mat r))⁻¹) := by
      have h1 : Tendsto (fun t : ℝ ↦ β • (x : Mat r) + t • (y : Mat r)) (𝓝[>] (0 : ℝ))
          (𝓝 (β • (x : Mat r))) := by
        have hc : Continuous (fun t : ℝ ↦ β • (x : Mat r) + t • (y : Mat r)) :=
          continuous_const.add (continuous_id.smul continuous_const)
        exact (hc.tendsto' 0 (β • (x : Mat r)) (by simp)).mono_left nhdsWithin_le_nhds
      have hc_inv : ContinuousAt (Inv.inv : Mat r → Mat r) (β • (x : Mat r)) :=
        ContinuousAt.matrix_inv continuousAt_id (hx.smul hβ).det_pos.ne'
      exact hc_inv.tendsto.comp h1
    have hg1_lim : Tendsto g₁ (𝓝[>] (0 : ℝ)) (𝓝 u₀) := by
      rw [tendsto_subtype_rng]
      have hev : (fun t : ℝ ↦ (g₁ t : Mat r)) =ᶠ[𝓝[>] (0 : ℝ)] fun t ↦
          (α / β) • (y : Mat r) - ((α - β) / β) •
            (t • ((y : Mat r) * (β • (x : Mat r) + t • (y : Mat r))⁻¹ * (y : Mat r))) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        have hty := posDefCone_smul hy ht
        dsimp only [g₁]
        rw [Submodule.coe_smul_of_tower, coe_symPsi_fst_inv_eq hα hβ hx hty,
          Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
          smul_sub]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.mul_assoc]
        have hc1 : t⁻¹ * (α / β * t) = α / β := by field_simp [ht.ne']
        have hc2 : t⁻¹ * ((α - β) / β * (t * t)) = (α - β) / β * t := by
          field_simp [ht.ne']
        rw [hc1, hc2]
      have hlim2 : Tendsto (fun t : ℝ ↦
          (α / β) • (y : Mat r) - ((α - β) / β) •
            (t • ((y : Mat r) * (β • (x : Mat r) + t • (y : Mat r))⁻¹ * (y : Mat r))))
          (𝓝[>] (0 : ℝ)) (𝓝 (u₀ : Mat r)) := by
        have h0 : Tendsto (fun t : ℝ ↦ t • ((y : Mat r) *
            (β • (x : Mat r) + t • (y : Mat r))⁻¹ * (y : Mat r))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hmul : Tendsto (fun t : ℝ ↦ (y : Mat r) *
              (β • (x : Mat r) + t • (y : Mat r))⁻¹ * (y : Mat r)) (𝓝[>] (0 : ℝ))
              (𝓝 ((y : Mat r) * (β • (x : Mat r))⁻¹ * (y : Mat r))) :=
            (tendsto_const_nhds.mul hinv_lim).mul tendsto_const_nhds
          simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).smul hmul
        simpa [u₀] using tendsto_const_nhds.sub (h0.const_smul ((α - β) / β))
      exact hlim2.congr' hev.symm
    have hg2_lim : Tendsto g₂ (𝓝[>] (0 : ℝ)) (𝓝 v₀) := by
      rw [tendsto_subtype_rng]
      have hev : (fun t : ℝ ↦ (g₂ t : Mat r)) =ᶠ[𝓝[>] (0 : ℝ)] fun t ↦
          (x : Mat r) + (α - β) •
            ((x : Mat r) * (β • (x : Mat r) + t • (y : Mat r))⁻¹ * (x : Mat r)) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        have hty := posDefCone_smul hy ht
        dsimp only [g₂]
        rw [coe_symPsi_snd_inv_eq hα hβ hx hty]
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
      have hlim2 : Tendsto (fun t : ℝ ↦
          (x : Mat r) + (α - β) •
            ((x : Mat r) * (β • (x : Mat r) + t • (y : Mat r))⁻¹ * (x : Mat r)))
          (𝓝[>] (0 : ℝ)) (𝓝 (v₀ : Mat r)) := by
        have hmul : Tendsto (fun t : ℝ ↦ (x : Mat r) *
            (β • (x : Mat r) + t • (y : Mat r))⁻¹ * (x : Mat r)) (𝓝[>] (0 : ℝ))
            (𝓝 ((x : Mat r) * (β • (x : Mat r))⁻¹ * (x : Mat r))) :=
          (tendsto_const_nhds.mul hinv_lim).mul tendsto_const_nhds
        have hval : (x : Mat r) + (α - β) • ((x : Mat r) * (β • (x : Mat r))⁻¹ * (x : Mat r)) =
            (v₀ : Mat r) := by
          rw [mat_smul_inv hx hβ.ne', mul_smul_comm, smul_mul_assoc,
            Matrix.mul_nonsing_inv _ hx.det_pos.ne'.isUnit, Matrix.one_mul, smul_smul,
            Submodule.coe_smul_of_tower]
          conv_lhs => lhs; rw [← one_smul ℝ (x : Mat r)]
          rw [← add_smul]
          congr 1
          field_simp [hβ.ne']
          ring
        simpa [← hval] using
          (tendsto_const_nhds (x := (x : Mat r))).add (hmul.const_smul (α - β))
      exact hlim2.congr' hev.symm
    have hFU_lim : Tendsto (fun t : ℝ ↦ FU (g₁ t)) (𝓝[>] (0 : ℝ)) (𝓝 (FU y)) := by
      have hcont := (hFU_cd.continuousOn.continuousAt
        ((TauCeti.isOpen_posDefMatrix r).mem_nhds hu₀_mem)).tendsto
      rw [hFU_scale y hy (α / β) (div_pos hα hβ)] at hcont
      exact hcont.comp hg1_lim
    have hFV_lim : Tendsto (fun t : ℝ ↦ FV (g₂ t)) (𝓝[>] (0 : ℝ)) (𝓝 (FV x)) := by
      have hcont := (hFV_cd.continuousOn.continuousAt
        ((TauCeti.isOpen_posDefMatrix r).mem_nhds hv₀_mem)).tendsto
      rw [hFV_scale x hx (α / β) (div_pos hα hβ)] at hcont
      exact hcont.comp hg2_lim
    have hFY_lim : Tendsto (fun t : ℝ ↦ FX x + FY (t • y)) (𝓝[>] (0 : ℝ)) (𝓝 (FX x + FY y)) := by
      have hev : (fun t : ℝ ↦ FX x + FY (t • y)) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ FX x + FY y := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [hFY_scale y hy t ht]
      exact tendsto_const_nhds.congr' hev.symm
    have hev_eq : (fun t : ℝ ↦ FU (g₁ t) + FV (g₂ t)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun t ↦ FX x + FY (t • y) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hty := posDefCone_smul hy ht
      have huv := symPsi_mem_posDefCone hx hty hα.le hβ.le
      dsimp only [g₁, g₂]
      rw [hFU_scale _ (symmetricInv_mem_posDefCone huv.1) t⁻¹ (inv_pos.mpr ht)]
      exact hF_eq x hx (t • y) hty
    exact tendsto_nhds_unique ((hFU_lim.add hFV_lim).congr' hev_eq) hFY_lim
  let γ : ℝ := FU (symOne r) - FY (symOne r)
  have hFV_eq_FX : ∀ w ∈ posDefCone r, FV w = FX w - γ := fun w hw ↦ by
    have h := hsep w hw (symOne r) (symOne_mem_posDefCone r)
    dsimp only [γ]
    linarith
  have hFY_eq_FU : ∀ w ∈ posDefCone r, FY w = FU w - γ := fun w hw ↦ by
    have h := hsep (symOne r) (symOne_mem_posDefCone r) w hw
    have h1 := hFV_eq_FX (symOne r) (symOne_mem_posDefCone r)
    dsimp only [γ] at h1 ⊢
    linarith
  have hG_FX_FV : ∀ w ∈ posDefCone r, symGrad FX w = symGrad FV w := fun w hw ↦ by
    refine (eq_symGrad_of_fderiv_eq_trace fun h ↦ ?_).symm
    have hev : FX =ᶠ[𝓝 w] fun z ↦ FV z + γ := by
      filter_upwards [(TauCeti.isOpen_posDefMatrix r).mem_nhds hw] with z hz
      linarith [hFV_eq_FX z hz]
    have hdv := (hFV_diff.differentiableAt
      ((TauCeti.isOpen_posDefMatrix r).mem_nhds hw)).hasFDerivAt.add_const γ
    have hd := hdv.congr_of_eventuallyEq hev
    rw [hd.fderiv, fderiv_eq_trace_symGrad_mul]
  have hG_FU_neg_FV : ∀ x ∈ posDefCone r, symGrad FU x = -symGrad FV x := by
    intro x hx
    have hgrad_FU := fun (w : SymMat r) (hw : w ∈ posDefCone r) (ρ : ℝ) (hρ : 0 < ρ) ↦
      symGrad_smul (fun z hz ↦ hFU_scale z hz ρ hρ) hw hρ.ne'
    have hgrad_FV := fun (w : SymMat r) (hw : w ∈ posDefCone r) (ρ : ℝ) (hρ : 0 < ρ) ↦
      symGrad_smul (fun z hz ↦ hFV_scale z hz ρ hρ) hw hρ.ne'
    have h1 := eq_symGrad_add_of_symPsi_inv_eq hα hβ hFU_diff hFV_diff hFX_diff 1 1 1
      (fun x' hx' y' hy' ↦ by simpa using hF_eq x' hx' y' hy') hx hx
    have hu1 : TauCeti.symmetricInv (symPsi α β x x).1 = ((α + 1) / (β + 1)) • x := by
      simpa using symPsi_fst_inv_smul hα hβ hx zero_lt_one
    have hv1 : TauCeti.symmetricInv (symPsi α β x x).2 = ((α + 1) / (β + 1)) • x := by
      simpa using symPsi_snd_inv_smul hα hβ hx zero_lt_one
    rw [hu1, hv1, hG_FX_FV x hx] at h1
    have hsum : ((β • x + x : SymMat r) : Mat r) = (β + 1) • (x : Mat r) := by
      rw [Submodule.coe_add, Submodule.coe_smul_of_tower]
      conv_lhs => rhs; rw [← one_smul ℝ (x : Mat r)]
      rw [← add_smul]
    have hβ1 : β + 1 ≠ 0 := by positivity
    have hα1 : α + 1 ≠ 0 := by positivity
    have hxu := hx.det_pos.ne'.isUnit
    have hzy : ((β • x + x : SymMat r) : Mat r)⁻¹ * (x : Mat r) = (β + 1)⁻¹ • 1 := by
      rw [hsum, mat_smul_inv hx hβ1, smul_mul_assoc, Matrix.nonsing_inv_mul _ hxu]
    have hyz : (x : Mat r) * ((β • x + x : SymMat r) : Mat r)⁻¹ = (β + 1)⁻¹ • 1 := by
      rw [hsum, mat_smul_inv hx hβ1, mul_smul_comm, Matrix.mul_nonsing_inv _ hxu]
    rw [hzy, hyz] at h1
    simp only [one_smul] at h1
    rw [hgrad_FU x hx _ (div_pos (by positivity) (by positivity)),
      hgrad_FV x hx _ (div_pos (by positivity) (by positivity))] at h1
    simp only [Submodule.coe_smul_of_tower, inv_div, smul_mul_assoc, mul_smul_comm,
      one_mul, Matrix.mul_one, smul_smul] at h1
    have hcomb : ((α - β) / ((β + 1) * (α + 1))) • (symGrad FU x : Mat r) =
        (-((α - β) / ((β + 1) * (α + 1)))) • (symGrad FV x : Mat r) := by
      have hc1 : (α - β) * ((β + 1)⁻¹ * ((β + 1) * ((α + 1)⁻¹ * (β + 1)⁻¹))) =
          (α - β) / ((β + 1) * (α + 1)) := by field_simp [hβ1, hα1]
      have hc2 : α * (β⁻¹ * ((β + 1) * (α + 1)⁻¹)) -
          (α - β) * (β⁻¹ * ((β + 1)⁻¹ * ((β + 1) * ((α + 1)⁻¹ * (β + 1)⁻¹)))) - 1 =
          (α - β) / ((β + 1) * (α + 1)) := by field_simp [hβ.ne', hβ1, hα1]; ring
      have h0 : ((α - β) * ((β + 1)⁻¹ * ((β + 1) * ((α + 1)⁻¹ * (β + 1)⁻¹)))) •
            (symGrad FU x : Mat r) +
          (α * (β⁻¹ * ((β + 1) * (α + 1)⁻¹)) -
            (α - β) * (β⁻¹ * ((β + 1)⁻¹ * ((β + 1) * ((α + 1)⁻¹ * (β + 1)⁻¹)))) - 1) •
            (symGrad FV x : Mat r) = 0 := by
        have hsub := sub_eq_zero.mpr h1
        simp only [div_eq_mul_inv, mul_assoc] at hsub
        rw [← hsub]
        module
      rw [hc1, hc2] at h0
      simpa [neg_smul] using eq_neg_of_add_eq_zero_left h0
    have hcoeff_ne : (α - β) / ((β + 1) * (α + 1)) ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr hαβ) (mul_ne_zero hβ1 hα1)
    apply Subtype.ext
    rw [Submodule.coe_neg]
    have hsm := congrArg (((α - β) / ((β + 1) * (α + 1)))⁻¹ • ·) hcomb
    rw [smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul, smul_smul, mul_neg,
      inv_mul_cancel₀ hcoeff_ne, neg_one_smul] at hsm
    exact hsm
  let C₀ : ℝ := FU (symOne r) + FV (symOne r)
  have hFU_add_FV_const : ∀ w ∈ posDefCone r, FU w + FV w = C₀ := by
    have hzero : ∀ w ∈ posDefCone r, fderiv ℝ (fun z ↦ FU z + FV z) w = 0 := fun w hw ↦ by
      have hd1 := (hFU_diff.differentiableAt
        ((TauCeti.isOpen_posDefMatrix r).mem_nhds hw)).hasFDerivAt
      have hd2 := (hFV_diff.differentiableAt
        ((TauCeti.isOpen_posDefMatrix r).mem_nhds hw)).hasFDerivAt
      rw [show (fun z ↦ FU z + FV z) = FU + FV from rfl, (hd1.add hd2).fderiv]
      ext h
      have hadd_apply : (fderiv ℝ FU w + fderiv ℝ FV w) h =
          fderiv ℝ FU w h + fderiv ℝ FV w h := rfl
      rw [zero_apply, hadd_apply, fderiv_eq_trace_symGrad_mul, fderiv_eq_trace_symGrad_mul,
        hG_FU_neg_FV w hw, Submodule.coe_neg, Matrix.neg_mul, Matrix.trace_neg, neg_add_cancel]
    exact is_const_on_posDefCone_of_fderiv_eq_zero (hFU_diff.add hFV_diff) hzero
  let nFV : SymMat r → ℝ := fun w ↦ C₀ - FV w
  have hnFV_cd : ContDiffOn ℝ 2 nFV (posDefCone r) := contDiffOn_const.sub hFV_cd
  have hnFV_diff : DifferentiableOn ℝ nFV (posDefCone r) := hFV_diff.const_sub C₀
  have hgnFV (w : SymMat r) (hw : w ∈ posDefCone r) : symGrad nFV w = -symGrad FV w := by
    refine (eq_symGrad_of_fderiv_eq_trace fun h ↦ ?_).symm
    have hd := (hFV_diff.differentiableAt
      ((TauCeti.isOpen_posDefMatrix r).mem_nhds hw)).hasFDerivAt.const_sub C₀
    change fderiv ℝ nFV w h = _
    rw [show nFV = fun z ↦ C₀ - FV z from rfl, hd.fderiv, neg_apply, Submodule.coe_neg,
      Matrix.neg_mul, Matrix.trace_neg, fderiv_eq_trace_symGrad_mul]
  have hFU_FV_eq : ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      FU (TauCeti.symmetricInv (symPsi α β x y).1) -
        nFV (TauCeti.symmetricInv (symPsi α β x y).2) = nFV y - FU x := fun x hx y hy ↦ by
    dsimp only [nFV]
    have h1 := hF_eq x hx y hy
    have hFVx := hFV_eq_FX x hx
    have hFYy := hFY_eq_FU y hy
    have hc_x := hFU_add_FV_const x hx
    have hc_y := hFU_add_FV_const y hy
    linarith
  have hgnFV_eq_FU : ∀ w ∈ posDefCone r, symGrad nFV w = symGrad FU w := fun w hw ↦ by
    rw [hgnFV w hw, hG_FU_neg_FV w hw]
  have hlyap := eq_symGrad_second_step_lyapunov hα hβ hαβ hFU_cd hnFV_cd hFU_scale hgnFV_eq_FU
    hFU_FV_eq
  have hFU_FV_diff : ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      FU (TauCeti.symmetricInv (symPsi α β x y).1) - FU y =
        -(FV (TauCeti.symmetricInv (symPsi α β x y).2) - FV x) := fun x hx y hy ↦ by
    have h1 := hF_eq x hx y hy
    have hFVx := hFV_eq_FX x hx
    have hFYy := hFY_eq_FU y hy
    linarith
  have htr : ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      ((symGrad FU y : Mat r) * (x : Mat r)).trace =
        ((symGrad FU x : Mat r) * (x : Mat r) * (y : Mat r)⁻¹ * (x : Mat r)).trace := by
    intro x hx y hy
    have heq := trace_eq_of_symPsi_diff_eq hα hβ hαβ hFU_diff hFV_diff hFU_scale
      hFU_FV_diff x hx y hy
    rw [← neg_eq_iff_eq_neg.mpr (hG_FU_neg_FV x hx), Submodule.coe_neg, Matrix.neg_mul,
      Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg, neg_neg] at heq
    exact heq
  obtain ⟨γU, hFU_const⟩ := const_of_lyapunov_and_trace_eq hFU_cd
    (fun w hw ↦ hFU_scale w hw 2 (by norm_num)) hlyap htr
  have hFV_const : ∃ γV : ℝ, ∀ w ∈ posDefCone r, FV w = γV := by
    have hzero : ∀ w ∈ posDefCone r, fderiv ℝ FV w = 0 := fun w hw ↦ by
      ext h
      rw [zero_apply, fderiv_eq_trace_symGrad_mul,
        show symGrad FV w = -symGrad FU w from by rw [hG_FU_neg_FV w hw, neg_neg]]
      have hfu0 : fderiv ℝ FU w = 0 := by
        have hev : FU =ᶠ[𝓝 w] fun _ ↦ γU := by
          filter_upwards [(TauCeti.isOpen_posDefMatrix r).mem_nhds hw] with z hz
          exact hFU_const z hz
        rw [hev.fderiv_eq, fderiv_const_apply]
      have htrace0 : ((symGrad FU w : Mat r) * (h : Mat r)).trace = 0 := by
        rw [← fderiv_eq_trace_symGrad_mul, hfu0, zero_apply]
      rw [Submodule.coe_neg, Matrix.neg_mul, Matrix.trace_neg, htrace0, neg_zero]
    exact ⟨FV (symOne r), is_const_on_posDefCone_of_fderiv_eq_zero hFV_diff hzero⟩
  obtain ⟨γV, hFV_const'⟩ := hFV_const
  refine ⟨γU, γV, γV + γ, γU - γ, fun w hw ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · have h := hFU_const w hw; dsimp only [FU] at h; linarith
  · have h := hFV_const' w hw; dsimp only [FV] at h; linarith
  · have h := hFV_const' w hw; rw [hFV_eq_FX w hw] at h; dsimp only [FX] at h; linarith
  · have h := hFU_const w hw; have hFYw := hFY_eq_FU w hw; dsimp only [FY] at hFYw; linarith

/-- Main matrix functional equation solver: given `C^2` radial GIG representations for
log-densities `gU, gV, gX, gY` satisfying the matrix log-density functional equation for distinct
`α, β > 0`, determines `lam : ℝ`, `A B : SymMat r`, and constants `γU γV γX γY : ℝ` giving the
matrix GIG log-density formulas on `posDefCone r`. -/
theorem solve_matrix_gig_functional_eqs
    {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β)
    {gU gV gX gY : SymMat r → ℝ}
    (hgs : ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      gU (symPsi α β x y).1 + gV (symPsi α β x y).2 = gX x + gY y)
    {a b l cU cV cX cY : SymMat r → ℝ}
    (ha_cd : ContDiffOn ℝ 2 a (posDefCone r))
    (hb_cd : ContDiffOn ℝ 2 b (posDefCone r))
    (hl_cd : ContDiffOn ℝ 2 l (posDefCone r))
    (hcU_cd : ContDiffOn ℝ 2 cU (posDefCone r))
    (hcV_cd : ContDiffOn ℝ 2 cV (posDefCone r))
    (hcX_cd : ContDiffOn ℝ 2 cX (posDefCone r))
    (hcY_cd : ContDiffOn ℝ 2 cY (posDefCone r))
    (hhu : ∀ w ∈ posDefCone r, ∀ τ : ℝ, 0 < τ →
      radialSectionInv gU w τ = -l w * Real.log τ - α * b w * τ - a w / τ + cU w)
    (hhv : ∀ w ∈ posDefCone r, ∀ τ : ℝ, 0 < τ →
      radialSectionInv gV w τ = l w * Real.log τ - b w * τ - β * a w / τ + cV w)
    (hhx : ∀ w ∈ posDefCone r, ∀ τ : ℝ, 0 < τ →
      radialSectionDirect gX w τ = -l w * Real.log τ - α * a w * τ - b w / τ + cX w)
    (hhy : ∀ w ∈ posDefCone r, ∀ τ : ℝ, 0 < τ →
      radialSectionDirect gY w τ = l w * Real.log τ - a w * τ - β * b w / τ + cY w) :
    ∃ (lam : ℝ) (A B : SymMat r) (γU γV γX γY : ℝ),
      (∀ x ∈ posDefCone r,
        gU x = (lam - ((r : ℝ) + 1) / 2) * Real.log (x : Matrix (Fin r) (Fin r) ℝ).det -
          α * ((B : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)).trace -
          ((A : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)⁻¹).trace + γU) ∧
      (∀ x ∈ posDefCone r,
        gV x = (-lam + ((r : ℝ) + 1) / 2) * Real.log (x : Matrix (Fin r) (Fin r) ℝ).det -
          ((B : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)).trace -
          β * ((A : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)⁻¹).trace + γV) ∧
      (∀ x ∈ posDefCone r,
        gX x = (lam - ((r : ℝ) + 1) / 2) * Real.log (x : Matrix (Fin r) (Fin r) ℝ).det -
          α * ((A : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)).trace -
          ((B : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)⁻¹).trace + γX) ∧
      (∀ x ∈ posDefCone r,
        gY x = (-lam + ((r : ℝ) + 1) / 2) * Real.log (x : Matrix (Fin r) (Fin r) ℝ).det -
          ((A : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)).trace -
          β * ((B : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)⁻¹).trace + γY) := by
  have hscale := scaling_identities_of_radial_gig hα.ne' hhu hhv hhx hhy
  have hsep := separate_matrix_functional_eqs hα hβ hgs hhu hhv hhx hhy
  have heval := eval_at_one_of_radial_gig hhu hhv hhx hhy
  obtain ⟨A, hA⟩ := identify_a_of_functional_eq hα hβ hαβ ha_cd
    (fun w hw ρ hρ ↦ (hscale w hw ρ hρ).1) (fun x hx y hy ↦ (hsep x hx y hy).1)
  obtain ⟨B, hB⟩ := identify_b_of_functional_eq hα hβ hαβ hb_cd
    (fun w hw ρ hρ ↦ (hscale w hw ρ hρ).2.1) (fun x hx y hy ↦ (hsep x hx y hy).2.1)
  obtain ⟨lamTilde, hl⟩ := identify_l_of_functional_eq hα hβ hαβ hl_cd
    (fun w hw ρ hρ ↦ (hscale w hw ρ hρ).2.2.1) (fun x hx y hy ↦ (hsep x hx y hy).2.2.2)
  have hcU_sc :
      ∀ w ∈ posDefCone r, ∀ ρ : ℝ, 0 < ρ → cU (ρ • w) = cU w + lamTilde * Real.log ρ :=
    fun w hw ρ hρ ↦ by rw [← hl w hw]; exact (hscale w hw ρ hρ).2.2.2.1
  have hcV_sc :
      ∀ w ∈ posDefCone r, ∀ ρ : ℝ, 0 < ρ → cV (ρ • w) = cV w - lamTilde * Real.log ρ :=
    fun w hw ρ hρ ↦ by rw [← hl w hw]; exact (hscale w hw ρ hρ).2.2.2.2.1
  have hcX_sc :
      ∀ w ∈ posDefCone r, ∀ ρ : ℝ, 0 < ρ → cX (ρ • w) = cX w - lamTilde * Real.log ρ :=
    fun w hw ρ hρ ↦ by rw [← hl w hw]; exact (hscale w hw ρ hρ).2.2.2.2.2.1
  have hcY_sc :
      ∀ w ∈ posDefCone r, ∀ ρ : ℝ, 0 < ρ → cY (ρ • w) = cY w + lamTilde * Real.log ρ :=
    fun w hw ρ hρ ↦ by rw [← hl w hw]; exact (hscale w hw ρ hρ).2.2.2.2.2.2
  obtain ⟨γU, γV, γX, γY, hcU, hcV, hcX, hcY⟩ := identify_c_of_functional_eq hα hβ hαβ
    hcU_cd hcV_cd hcX_cd hcY_cd hcU_sc hcV_sc hcX_sc hcY_sc
    (fun x hx y hy ↦ (hsep x hx y hy).2.2.1)
  refine ⟨-(lamTilde / (r : ℝ)) + ((r : ℝ) + 1) / 2, A, B, γU, γV, γX, γY,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hxinv := symmetricInv_mem_posDefCone hx
    obtain ⟨hgU, _, _, _⟩ := heval x hx
    rw [hgU, hA _ hxinv, hB _ hxinv, hcU _ hxinv, TauCeti.coe_symmetricInv,
      Matrix.nonsing_inv_nonsing_inv _ hx.det_pos.ne'.isUnit, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv, Real.log_inv]
    ring
  · have hxinv := symmetricInv_mem_posDefCone hx
    obtain ⟨_, hgV, _, _⟩ := heval x hx
    rw [hgV, hA _ hxinv, hB _ hxinv, hcV _ hxinv, TauCeti.coe_symmetricInv,
      Matrix.nonsing_inv_nonsing_inv _ hx.det_pos.ne'.isUnit, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv, Real.log_inv]
    ring
  · obtain ⟨_, _, hgX, _⟩ := heval x hx
    rw [hgX, hA x hx, hB x hx, hcX x hx]
    ring
  · obtain ⟨_, _, _, hgY⟩ := heval x hx
    rw [hgY, hA x hx, hB x hx, hcY x hx]
    ring

end Papers.arxiv_2602_12713
