module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronica Centorrino, Rawan Hoteit, Efe C.
   Balta, John Lygeros, "SPPID: Saddle-Point PID for Constrained Optimization", arXiv:2609.31086
   (v1), https://arxiv.org/abs/2609.31086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31086.Framework
public import Papers.arxiv_2609_31086.SaddleMatrices

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.Loewner.Kantorovich
import PaperLib.Optimization.Conic.SProcedure
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Affine Inequality-Constrained SPPI Contractivity and Primal–Dual Identifications

Section 5.2 and Appendix B of Veronica Centorrino, Rawan Hoteit, Efe C. Balta, and John Lygeros,
*SPPID: Saddle-Point PID for Constrained Optimization* (`arXiv:2609.31086v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Affine SPPI (§5.2)**: `IneqState`, `ineqPack`, `ineqPrimal`, `ineqXi`, `affineIneqMap`,
  `affineIneqSPPIField`, `Assumption1IneqStrong`, `affineIneqSPPIField_eq_zero_iff_isKKT`,
  `affineIneqSPPIField_inner_le`, `pi_spf_ineq_affine_contractivity`,
  `pi_spf_ineq_affine_weightedLogNormOn_le`, `monotoneOn_genSaddleGamma_kPin`,
  `tendsto_genSaddleGamma_kPin_atTop`, `tendsto_genSaddleCin_kPin_zero`.
- **Aug-PDGD / Prox-PDGD identifications (Appendix B)**: `quLiAugPDGDField`, `quLiKappa`,
  `quLiMetricP`, `quLiRateC`, `quLiAugPDGDField_eq_affineIneqSPPIField`, `quLiMetricP_posDef`,
  `reluVec_smul_of_nonneg`, `proxAugPDGDField`, `proxAugPDGDField_eq_affineIneqSPPIField`.
- **Prox-PDGD contractivity & refinement (Appendix B)**: `palRateNLPH`, `palRateNLPFeasible`,
  `palMetricP`, `exists_pal_optimal_params`, `palMetricP_posDef`, `pal_lmi`,
  `pal_weightedLogNormOn_le`, `contractivity_pal`,
  `exists_pal_not_contracting_under_ass1_counterexample`,
  `affine_ineq_contractivity_witness_fin2_fin1`.

## Source correspondence

- `sections/inequality_constraints.tex` (§5.2, Theorem 5.1, line 297):
  `affineIneqSPPIField`, `pi_spf_ineq_affine_contractivity`, `tendsto_genSaddleCin_kPin_zero`.
- `sections/appendix.tex` (Appendix B, Theorem B.1):
  `quLiAugPDGDField`, `proxAugPDGDField`, `palRateNLPFeasible`, `pal_lmi`, `contractivity_pal`.

## Formalization Notes

- **Theorem B.1 (`sections/appendix.tex`, lines 442–453)**: Literally cites
  Assumption 3.1 instead of Assumption 4.1, which supplies `(ρ, L, a_min,
  a_max)` in the Prox-PDGD rate NLP (cf. `sections/inequality_constraints.tex`, line 253).
  Under Assumption 3.1 alone (`f = 0`, `C = [[1]]`, `d = [1]`), `proxAugPDGDField` has a
  continuum of equilibria (`exists_pal_not_contracting_under_ass1_counterexample`); repaired via
  `Assumption1IneqStrong`.
-/

public section

namespace Papers.arxiv_2609_31086

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix MatrixOrder

noncomputable section

/-! ### 1. Inequality-Constrained State Space and Affine SPPI Dynamics -/

section AffineIneqDynamics

/-- Joint primal–dual state space `ℝ^{n + m}` for inequality-constrained SPPI `(x, ξ)`. -/
abbrev IneqState (n m : ℕ) := EuclideanSpace ℝ (Fin n ⊕ Fin m)

section StateProjections
variable {n m : ℕ}

/-- Pack primal state `x` and inequality integral state `ξ` into `IneqState n m`. -/
def ineqPack (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin m)) : IneqState n m :=
  WithLp.toLp 2 (Sum.elim x.ofLp ξ.ofLp)

theorem ineqPack_def (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin m)) :
    ineqPack x ξ = WithLp.toLp 2 (Sum.elim x.ofLp ξ.ofLp) := by rfl
@[simp, grind =] theorem ineqPack_apply_inl (x : EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin m)) (i : Fin n) : ineqPack x ξ (Sum.inl i) = x i := by rfl
@[simp, grind =] theorem ineqPack_apply_inr (x : EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin m)) (j : Fin m) : ineqPack x ξ (Sum.inr j) = ξ j := by rfl

/-- Continuous linear projection extracting the primal component `x` from `IneqState n m`. -/
def ineqPrimal : IneqState n m →L[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun z := WithLp.toLp 2 (fun i ↦ z (Sum.inl i))
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
    (continuous_pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl i)).continuous)

/-- Continuous linear projection extracting the dual state `ξ` from `IneqState n m`. -/
def ineqXi : IneqState n m →L[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun z := WithLp.toLp 2 (fun j ↦ z (Sum.inr j))
  map_add' _ _ := by ext j; rfl
  map_smul' _ _ := by ext j; rfl
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp
    (continuous_pi fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j)).continuous)

theorem ineqPrimal_def (z : IneqState n m) :
    ineqPrimal z = WithLp.toLp 2 (fun i ↦ z (Sum.inl i)) := by rfl
theorem ineqXi_def (z : IneqState n m) :
    ineqXi z = WithLp.toLp 2 (fun j ↦ z (Sum.inr j)) := by rfl
@[simp, grind =] theorem ineqPrimal_apply (z : IneqState n m) (i : Fin n) :
    ineqPrimal z i = z (Sum.inl i) := by rfl
@[simp, grind =] theorem ineqXi_apply (z : IneqState n m) (j : Fin m) :
    ineqXi z j = z (Sum.inr j) := by rfl
@[simp, grind =] theorem ineqPrimal_ineqPack (x : EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin m)) : ineqPrimal (ineqPack x ξ) = x := by ext i; rfl
@[simp, grind =] theorem ineqXi_ineqPack (x : EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin m)) : ineqXi (ineqPack x ξ) = ξ := by ext j; rfl
@[simp, grind =] theorem ineqPack_eta (z : IneqState n m) :
    ineqPack (ineqPrimal z) (ineqXi z) = z := by ext (i | j) <;> rfl
@[simp, grind =] theorem ineqPack_zero :
    ineqPack (0 : EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  ext (i | j) <;> rfl

private theorem ineqPack_sub (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin m)) :
    ineqPack (x₁ - x₂) (ξ₁ - ξ₂) = ineqPack x₁ ξ₁ - ineqPack x₂ ξ₂ := by ext (i | j) <;> rfl

@[simp, grind =] theorem ineqStateEquiv_ineqPack (x : EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin m)) :
    ineqStateEquiv n m (ineqPack x ξ) = sppidPack x 0 ξ := ineqStateEquiv_apply_sum x ξ
@[simp, grind =] theorem sppidPrimal_ineqStateEquiv_eq (z : IneqState n m) :
    sppidPrimal (ineqStateEquiv n m z) = ineqPrimal z := by
  ext i; exact sppidPrimal_ineqStateEquiv z i
@[simp, grind =] theorem sppidXi_ineqStateEquiv_eq (z : IneqState n m) :
    sppidXi (ineqStateEquiv n m z) = ineqXi z := by ext j; exact sppidXi_ineqStateEquiv z j

/-- Affine inequality constraint map `g(x) = C x - d` (`C ∈ ℝ^{m × n}`, `d ∈ ℝ^m`). -/
def affineIneqMap (C : Matrix (Fin m) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) := C.toEuclideanLin x - d

theorem affineIneqMap_def (C : Matrix (Fin m) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : affineIneqMap C d x = C.toEuclideanLin x - d := by rfl
@[simp, grind =] theorem affineIneqMap_apply (C : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    affineIneqMap C d x j = (C.toEuclideanLin x) j - d j := by rfl
@[simp, grind =] theorem jacobianMatrix_affineIneqMap (C : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix (affineIneqMap C d) x = C := by
  rw [show affineIneqMap C d = fun y ↦ C.toEuclideanLin y - d from funext fun _ ↦ rfl]
  exact jacobianMatrix_linear C d x

/-- Closed-loop SPPI vector field specialized to affine inequality constraints `g(x) = C x - d`
(§5.2). -/
def affineIneqSPPIField (f : EuclideanSpace ℝ (Fin n) → ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (kPin kIin : ℝ) (z : IneqState n m) : IneqState n m :=
  let r := reluVec (ineqXi z + kPin • (C.toEuclideanLin (ineqPrimal z) - d))
  ineqPack (-gradient f (ineqPrimal z) - Cᵀ.toEuclideanLin r) (-kIin • ineqXi z + kIin • r)

theorem affineIneqSPPIField_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (kPin kIin : ℝ) (z : IneqState n m) :
    affineIneqSPPIField f C d kPin kIin z =
      ineqPack (-gradient f (ineqPrimal z) -
          Cᵀ.toEuclideanLin (reluVec (ineqXi z + kPin • (C.toEuclideanLin (ineqPrimal z) - d))))
        (-kIin • ineqXi z +
          kIin • reluVec (ineqXi z + kPin • (C.toEuclideanLin (ineqPrimal z) - d))) := by rfl

@[simp, grind =] theorem affineIneqSPPIField_ineqPack (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin m)) (kPin kIin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin m)) :
    affineIneqSPPIField f C d kPin kIin (ineqPack x ξ) =
      ineqPack (-gradient f x - Cᵀ.toEuclideanLin (reluVec (ξ + kPin • (C.toEuclideanLin x - d))))
        (-kIin • ξ + kIin • reluVec (ξ + kPin • (C.toEuclideanLin x - d))) := by
  rw [affineIneqSPPIField_def, ineqPrimal_ineqPack, ineqXi_ineqPack]

/-- Isometric conjugacy between `affineIneqSPPIField` and `sppidField` at `p = 0, h = 0`. -/
theorem ineqStateEquiv_affineIneqSPPIField (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (kPeq kIeq kDeq kPin kIin : ℝ) (z : IneqState n m) :
    ineqStateEquiv n m (affineIneqSPPIField f C d kPin kIin z) =
      sppidField f (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 0))
        (affineIneqMap C d) kPeq kIeq kDeq kPin kIin (ineqStateEquiv n m z) := by
  have h0 : jacobianMatrix (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 0))
      (ineqPrimal z) = 0 := by
    rw [show (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 0)) =
      fun y ↦ (0 : Matrix (Fin 0) (Fin n) ℝ).toEuclideanLin y - 0 from
      funext fun _ ↦ by ext i; exact Fin.elim0 i]
    exact jacobianMatrix_linear 0 0 (ineqPrimal z)
  have hM : sppidMetricMatrix (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 0))
      kDeq (ineqPrimal z) = 1 := by
    rw [sppidMetricMatrix_def, h0, Matrix.transpose_zero, Matrix.zero_mul, smul_zero, add_zero]
  rw [affineIneqSPPIField_def, ineqStateEquiv_ineqPack, sppidField_def,
    sppidPrimal_ineqStateEquiv_eq, sppidNu_ineqStateEquiv, sppidXi_ineqStateEquiv_eq,
    sppidPrimalField_def, hM, inv_one, h0, Matrix.transpose_zero, jacobianMatrix_affineIneqMap,
    sppidEqDualField_def, antiWindupIneqField_def, affineIneqMap_def]
  congr 1
  · ext i; simp [Matrix.toEuclideanLin, sub_eq_add_neg]; ring
  · ext i; exact Fin.elim0 i
  · ext j; simp [smul_eq_mul]; ring

/-- Equilibria of `affineIneqSPPIField` coincide with KKT points of `min {f x | C x - d ≤ 0}`. -/
theorem affineIneqSPPIField_eq_zero_iff_isKKT (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin m)) {kPin kIin : ℝ}
    (hkPin : 0 < kPin) (hkIin : 0 < kIin) (xStar : EuclideanSpace ℝ (Fin n))
    (ξStar : EuclideanSpace ℝ (Fin m)) :
    affineIneqSPPIField f C d kPin kIin (ineqPack xStar ξStar) = 0 ↔
      IsKKT f (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 0))
        (affineIneqMap C d) xStar 0 ξStar := by
  rw [← (ineqStateEquiv n m).map_eq_zero_iff,
    ineqStateEquiv_affineIneqSPPIField f C d 0 1 0 kPin kIin, ineqStateEquiv_ineqPack]
  exact sppidPack_eq_zero_iff_isKKT f 0 (affineIneqMap C d) one_pos le_rfl hkPin hkIin xStar 0 ξStar

/-- Strong convexity, smoothness, and full-row-rank spectrum condition (`Assumption \ref{ass:1_eq}`
on `f` and `C`): `f` is `ρ`-strongly convex and `L`-smooth, and `cMin • 1 ≤ C * Cᵀ ≤ cMax • 1`. -/
def Assumption1IneqStrong (ρ L cMin cMax : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  IsStronglyConvex ρ f ∧ IsLSmooth L f ∧ 0 < cMin ∧ 0 < cMax ∧
    cMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ C * Cᵀ ∧ C * Cᵀ ≤ cMax • (1 : Matrix (Fin m) (Fin m) ℝ)

theorem assumption1IneqStrong_def (ρ L cMin cMax : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) : Assumption1IneqStrong ρ L cMin cMax f C =
      (IsStronglyConvex ρ f ∧ IsLSmooth L f ∧ 0 < cMin ∧ 0 < cMax ∧
        cMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ C * Cᵀ ∧
        C * Cᵀ ≤ cMax • (1 : Matrix (Fin m) (Fin m) ℝ)) := by rfl

@[simp, grind =] theorem assumption1IneqStrong_iff (ρ L cMin cMax : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (C : Matrix (Fin m) (Fin n) ℝ) :
    Assumption1IneqStrong ρ L cMin cMax f C ↔
      IsStronglyConvex ρ f ∧ IsLSmooth L f ∧ 0 < cMin ∧ 0 < cMax ∧
        cMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ C * Cᵀ ∧
        C * Cᵀ ≤ cMax • (1 : Matrix (Fin m) (Fin m) ℝ) := by rfl

end StateProjections
end AffineIneqDynamics

/-! ### 2. Contractivity and Gain-Saturation Limit of Affine SPPI (§5.2) -/

section AffineSPPIContractivity

private lemma weightedNorm_sub_le_exp_of_inner_le_general {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) (c : ℝ) {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {z₁ z₂ : ℝ → EuclideanSpace ℝ ι}
    (hz₁ : ∀ t ≥ 0, HasDerivWithinAt z₁ (F (z₁ t)) (Set.Ici 0) t)
    (hz₂ : ∀ t ≥ 0, HasDerivWithinAt z₂ (F (z₂ t)) (Set.Ici 0) t)
    (hinner : ∀ u v, ⟪u - v, P.toEuclideanLin (F u - F v)⟫_ℝ ≤ -c * P.weightedNorm (u - v) ^ 2) :
    ∀ t ≥ 0, P.weightedNorm (z₁ t - z₂ t) ≤ P.weightedNorm (z₁ 0 - z₂ 0) * Real.exp (-c * t) := by
  let P_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) P
  let V : ℝ → ℝ := fun s ↦ P.weightedNorm (z₁ s - z₂ s) ^ 2
  let V' : ℝ → ℝ := fun s ↦ 2 * ⟪z₁ s - z₂ s, P.toEuclideanLin (F (z₁ s) - F (z₂ s))⟫_ℝ
  have hV_eq : V = fun u ↦ ⟪z₁ u - z₂ u, P_clm (z₁ u - z₂ u)⟫_ℝ := funext fun u ↦ by
    simp only [V, Matrix.weightedNorm_sq_of_posSemidef hP.posSemidef, P_clm,
      Matrix.toEuclideanCLM_apply]
  have hdiff : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun u ↦ z₁ u - z₂ u)
      (F (z₁ s) - F (z₂ s)) (Set.Ici 0) s := fun s hs ↦ (hz₁ s hs).sub (hz₂ s hs)
  have hV_cont : ContinuousOn V (Set.Ici 0) := fun s hs ↦ by
    rw [hV_eq]; exact (Continuous.inner continuous_id P_clm.continuous).continuousAt
      |>.comp_continuousWithinAt (hdiff s hs).continuousWithinAt
  have hV_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Set.Ici s) s := fun s hs ↦ by
    have hd := (hdiff s hs).mono (Set.Ici_subset_Ici.mpr hs); rw [hV_eq]
    refine (HasDerivWithinAt.inner ℝ hd (P_clm.hasFDerivAt.comp_hasDerivWithinAt s hd)).congr_deriv
      ?_
    simp only [Function.comp_def, P_clm, Matrix.toEuclideanCLM_apply, V',
      Matrix.inner_toEuclideanLin_comm hP.isHermitian _ (z₁ s - z₂ s),
      real_inner_comm (P.toEuclideanLin _) (z₁ s - z₂ s), two_mul]
  intro t ht
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 2 * c) hV_cont hV_deriv
    (fun s _ ↦ by dsimp only [V', V]; linarith [hinner (z₁ s) (z₂ s)]) ht
  rw [sub_zero, show Real.exp (-(2 * c) * t) = Real.exp (-c * t) ^ 2 by
    rw [sq, ← Real.exp_add]; congr 1; ring, ← mul_pow] at hgron
  exact (abs_le_of_sq_le_sq' hgron (mul_nonneg (Matrix.weightedNorm_nonneg _ _)
    (Real.exp_nonneg _))).2

private lemma genSaddleMatrix_toEuclideanLin_ineqPack {n m : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin m) ℝ) (α β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin m)) :
    (genSaddleMatrix B C G α β).toEuclideanLin (ineqPack x ξ) =
      ineqPack ((-B - α • (Cᵀ * G * C)).toEuclideanLin x + (-(Cᵀ * G)).toEuclideanLin ξ)
        (((β * α) • (G * C)).toEuclideanLin x + (-(β • (1 - G))).toEuclideanLin ξ) := by
  ext (i | j) <;>
    simp [genSaddleMatrix_def, ineqPack_def, Matrix.toEuclideanLin, Matrix.fromBlocks_mulVec,
      Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mul_assoc]

private lemma exists_genSaddle_secant_affineIneqSPPIField {n m : ℕ}
    {ρ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hc : IsStronglyConvex ρ f) (hs : IsLSmooth L f)
    (C : Matrix (Fin m) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin m)) (kPin kIin : ℝ)
    (z₁ z₂ : IneqState n m) :
    ∃ (B : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ),
      B.IsSymm ∧ ρ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ B ∧
      B ≤ L • (1 : Matrix (Fin n) (Fin n) ℝ) ∧ G.IsSymm ∧ 0 ≤ G ∧ G ≤ 1 ∧
      affineIneqSPPIField f C d kPin kIin z₁ - affineIneqSPPIField f C d kPin kIin z₂ =
        (genSaddleMatrix B C G kPin kIin).toEuclideanLin (z₁ - z₂) := by
  let x₁ := ineqPrimal z₁; let ξ₁ := ineqXi z₁; let x₂ := ineqPrimal z₂; let ξ₂ := ineqXi z₂
  let y₁ := ξ₁ + kPin • (C.toEuclideanLin x₁ - d); let y₂ := ξ₂ + kPin • (C.toEuclideanLin x₂ - d)
  obtain ⟨B, hB_symm, hB_lo, hB_hi, hB_sec⟩ :=
    exists_symm_secant_of_isStronglyConvex_of_isLSmooth hc hs x₁ x₂
  obtain ⟨w, hw_mem, hw_sec⟩ := exists_diag_secant_reluVec y₁ y₂
  let G : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal w
  obtain ⟨hG_psd, hG1⟩ := diag_posSemidef_and_le_one_of_mem_Icc hw_mem
  refine ⟨B, G, hB_symm, hB_lo, hB_hi, Matrix.isSymm_diagonal w,
    Matrix.nonneg_iff_posSemidef.mpr hG_psd, hG1, ?_⟩
  have hr_sub : reluVec y₁ - reluVec y₂ =
      G.toEuclideanLin (ξ₁ - ξ₂) + kPin • (G * C).toEuclideanLin (x₁ - x₂) := by
    have hy : y₁ - y₂ = (ξ₁ - ξ₂) + kPin • C.toEuclideanLin (x₁ - x₂) := by
      dsimp only [y₁, y₂]; rw [map_sub]; ext j; simp [smul_eq_mul]; ring
    rw [hw_sec, hy, map_add, map_smul, Matrix.mul_toEuclideanLin_apply]
  rw [affineIneqSPPIField_def, affineIneqSPPIField_def, ← ineqPack_sub,
    show z₁ - z₂ = ineqPack (x₁ - x₂) (ξ₁ - ξ₂) by rw [ineqPack_sub, ineqPack_eta, ineqPack_eta],
    genSaddleMatrix_toEuclideanLin_ineqPack]
  congr 1
  · rw [show (-gradient f x₁ - Cᵀ.toEuclideanLin (reluVec y₁)) -
        (-gradient f x₂ - Cᵀ.toEuclideanLin (reluVec y₂)) =
        -(gradient f x₁ - gradient f x₂) - Cᵀ.toEuclideanLin (reluVec y₁ - reluVec y₂) by
      rw [map_sub]; abel, ← hB_sec, hr_sub, map_add, map_smul, ← Matrix.mul_toEuclideanLin_apply,
      ← Matrix.mul_toEuclideanLin_apply, Matrix.mul_assoc]
    ext i; simp [Matrix.toEuclideanLin]; ring
  · rw [show (-kIin • ξ₁ + kIin • reluVec y₁) - (-kIin • ξ₂ + kIin • reluVec y₂) =
        -kIin • (ξ₁ - ξ₂) + kIin • (reluVec y₁ - reluVec y₂) by
      rw [smul_sub, neg_smul, neg_smul, smul_sub]; abel, hr_sub, smul_add, smul_smul]
    ext j; simp [Matrix.toEuclideanLin]; ring

/-- Global one-sided Lipschitz pairing inequality for `affineIneqSPPIField` in `genSaddleMetricP`.
-/
theorem affineIneqSPPIField_inner_le {n m : ℕ} [NeZero n]
    {ρ L cMin cMax : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    (hass : Assumption1IneqStrong ρ L cMin cMax f C) (d : EuclideanSpace ℝ (Fin m))
    {kPin kIin ε : ℝ} (hkPin : 0 < kPin) (hkIin : 0 < kIin) (hε : 0 < ε) (z₁ z₂ : IneqState n m) :
    let γ := genSaddleGamma ρ L cMin cMax kPin kIin ε
    let cIn := genSaddleCin cMin kPin kIin γ
    let P := genSaddleMetricP C kPin kIin γ
    ⟪z₁ - z₂, P.toEuclideanLin
      (affineIneqSPPIField f C d kPin kIin z₁ - affineIneqSPPIField f C d kPin kIin z₂)⟫_ℝ ≤
      -cIn * P.weightedNorm (z₁ - z₂) ^ 2 := by
  intro γ cIn P; have ⟨hc, hs, hcMin, hcMax, hC_lo, hC_hi⟩ := hass
  have hP := genSaddleMetricP_posDef (bMin := ρ) (bMax := L) (cMin := cMin) hcMax hkPin hkIin hε
    hC_hi
  obtain ⟨B, G, hB_symm, hB_lo, hB_hi, hG_symm, hG0, hG1, hsec⟩ :=
    exists_genSaddle_secant_affineIneqSPPIField hc hs C d kPin kIin z₁ z₂
  rw [hsec, ← Matrix.mul_toEuclideanLin_apply, Matrix.weightedNorm_sq_of_posSemidef hP.posSemidef]
  exact genSaddle_inner_le hc.pos hs.pos hcMin hcMax hkPin hkIin hε
    hB_symm hG_symm hG0 hG1 hB_lo hB_hi hC_lo hC_hi (z₁ - z₂)

/-- **Global exponential contractivity of affine SPPI** (Theorem 5.1). -/
theorem pi_spf_ineq_affine_contractivity {n m : ℕ} [NeZero n]
    {ρ L cMin cMax : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    (hass : Assumption1IneqStrong ρ L cMin cMax f C) (d : EuclideanSpace ℝ (Fin m))
    {kPin kIin ε : ℝ} (hkPin : 0 < kPin) (hkIin : 0 < kIin) (hε : 0 < ε) :
    let γ := genSaddleGamma ρ L cMin cMax kPin kIin ε
    let cIn := genSaddleCin cMin kPin kIin γ
    let P := genSaddleMetricP C kPin kIin γ
    0 < γ ∧ 0 < cIn ∧ P.PosDef ∧ ∀ z₁ z₂ : ℝ → IneqState n m,
      (∀ t ≥ 0, HasDerivWithinAt z₁ (affineIneqSPPIField f C d kPin kIin (z₁ t)) (Set.Ici 0) t) →
      (∀ t ≥ 0, HasDerivWithinAt z₂ (affineIneqSPPIField f C d kPin kIin (z₂ t)) (Set.Ici 0) t) →
      ∀ t ≥ 0, P.weightedNorm (z₁ t - z₂ t) ≤
        P.weightedNorm (z₁ 0 - z₂ 0) * Real.exp (-cIn * t) := by
  intro γ cIn P; have ⟨_, _, hcMin, hcMax, _, hC_hi⟩ := hass
  have hγ := genSaddleGamma_pos (bMin := ρ) (bMax := L) (cMin := cMin) (cMax := cMax) (α := kPin)
    hkIin hε
  have hP := genSaddleMetricP_posDef (bMin := ρ) (bMax := L) (cMin := cMin) hcMax hkPin hkIin hε
    hC_hi
  exact ⟨hγ, genSaddleCin_pos hcMin hkPin hkIin hγ, hP, fun z₁ z₂ hz₁ hz₂ ↦
    weightedNorm_sub_le_exp_of_inner_le_general hP cIn hz₁ hz₂
      (affineIneqSPPIField_inner_le hass d hkPin hkIin hε)⟩

private def ineqPackCLM (n m : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →L[ℝ] IneqState n m where
  toFun q := ineqPack q.1 q.2
  map_add' _ _ := by ext (i | j) <;> rfl
  map_smul' _ _ := by ext (i | j) <;> rfl
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin n ⊕ Fin m ↦ ℝ)).comp <| continuous_pi fun idx ↦ by
    rcases idx with i | j
    · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd

private lemma hasFDerivAt_reluVec_of_forall_ne_zero {m : ℕ} {y : EuclideanSpace ℝ (Fin m)}
    (hy : ∀ j, y j ≠ 0) :
    HasFDerivAt reluVec (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.diagonal (fun j : Fin m ↦ if 0 < y j then (1 : ℝ) else 0))) y := by
  have hcoord : ∀ j : Fin m, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin m) ↦ max (v j) 0)
      ((if 0 < y j then (1 : ℝ) else 0) • EuclideanSpace.proj (𝕜 := ℝ) j) y := fun j ↦ by
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := y)
    rcases lt_or_gt_of_ne (hy j) with hlt | hgt
    · refine (((hasDerivAt_const (y j) (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hlt) fun s hs ↦
          max_eq_right hs.le)).comp_hasFDerivAt y hproj).congr_fderiv ?_
      split_ifs with h <;> [linarith; rfl]
    · refine (((hasDerivAt_id (y j)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hgt) fun s hs ↦
          max_eq_left hs.le)).comp_hasFDerivAt y hproj).congr_fderiv ?_
      split_ifs with h <;> [rfl; linarith]
  have hlp := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp
    y (hasFDerivAt_pi.mpr hcoord)
  rw [show reluVec = (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearMap ∘
    fun x i ↦ max (x i) 0 by ext v j; simp [reluVec_apply]]
  refine hlp.congr_fderiv ?_
  ext v j
  simp [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.mulVec_diagonal,
    EuclideanSpace.proj]
  split_ifs <;> simp

/-- Pointwise Fréchet derivative `J_F̄(z)` and weighted logarithmic-norm bound `μ_P(J_F̄(z)) ≤ -cIn`
outside `ξ_j + kPin * (C x - d)_j = 0` (Theorem 5.1). -/
theorem pi_spf_ineq_affine_weightedLogNormOn_le {n m : ℕ} [NeZero n]
    {ρ L cMin cMax : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    (hass : Assumption1IneqStrong ρ L cMin cMax f C) (d : EuclideanSpace ℝ (Fin m))
    {kPin kIin ε : ℝ} (hkPin : 0 < kPin) (hkIin : 0 < kIin) (hε : 0 < ε) {z : IneqState n m}
    (hf₂ : ContDiffAt ℝ 2 f (ineqPrimal z))
    (hy : ∀ j, (ineqXi z + kPin • (C.toEuclideanLin (ineqPrimal z) - d)) j ≠ 0) :
    let y := ineqXi z + kPin • (C.toEuclideanLin (ineqPrimal z) - d)
    let G := Matrix.diagonal (fun j : Fin m ↦ if 0 < y j then (1 : ℝ) else 0)
    let J := genSaddleMatrix (Optimization.hessianMatrix f (ineqPrimal z)) C G kPin kIin
    let γ := genSaddleGamma ρ L cMin cMax kPin kIin ε
    let cIn := genSaddleCin cMin kPin kIin γ
    let P := genSaddleMetricP C kPin kIin γ
    HasFDerivAt (affineIneqSPPIField f C d kPin kIin) (Matrix.toEuclideanCLM (𝕜 := ℝ) J) z ∧
      weightedLogNormOn P J ≤ -cIn := by
  intro y G J γ cIn P; have ⟨hc, hs, hcMin, hcMax, hC_lo, hC_hi⟩ := hass
  have hfgrad_diff : DifferentiableAt ℝ (gradient f) (ineqPrimal z) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.differentiableAt.comp _
      ((hf₂.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hfgrad : HasFDerivAt (fun w : IneqState n m ↦ gradient f (ineqPrimal w))
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Optimization.hessianMatrix f (ineqPrimal z))).comp
        ineqPrimal) z :=
    (hfgrad_diff.hasFDerivAt.comp z ineqPrimal.hasFDerivAt).congr_fderiv
      (by ext w i; simp [Matrix.toEuclideanCLM_apply, ← hessianMatrix_toEuclideanLin_apply hf₂])
  let cCLM := C.toEuclideanLin.toContinuousLinearMap
  let ctCLM := Cᵀ.toEuclideanLin.toContinuousLinearMap
  let yCLM : IneqState n m →L[ℝ] EuclideanSpace ℝ (Fin m) := ineqXi + kPin • cCLM.comp ineqPrimal
  have hy_fd : HasFDerivAt (fun w : IneqState n m ↦
      ineqXi w + kPin • (C.toEuclideanLin (ineqPrimal w) - d)) yCLM z := by
    rw [show (fun w : IneqState n m ↦ ineqXi w + kPin • (C.toEuclideanLin (ineqPrimal w) - d)) =
      fun w ↦ yCLM w - kPin • d by ext w j; simp [yCLM, cCLM, smul_sub, add_sub_assoc]]
    exact yCLM.hasFDerivAt.sub_const (kPin • d)
  have hr_fd : HasFDerivAt (reluVec ∘ fun w ↦ ineqXi w + kPin • (C.toEuclideanLin (ineqPrimal w) -
      d)) ((Matrix.toEuclideanCLM (𝕜 := ℝ) G).comp yCLM) z :=
    HasFDerivAt.comp z (hasFDerivAt_reluVec_of_forall_ne_zero (y := y) hy) hy_fd
  have hprim := hfgrad.neg.sub (ctCLM.hasFDerivAt.comp z hr_fd)
  have hdual := ((ineqXi.hasFDerivAt (x := z)).const_smul (-kIin)).add (hr_fd.const_smul kIin)
  refine ⟨?_, ?_⟩
  · rw [show affineIneqSPPIField f C d kPin kIin = fun w ↦ ineqPackCLM n m
      (-gradient f (ineqPrimal w) - ctCLM (reluVec (ineqXi w +
        kPin • (C.toEuclideanLin (ineqPrimal w) - d))), -kIin • ineqXi w +
        kIin • reluVec (ineqXi w + kPin • (C.toEuclideanLin (ineqPrimal w) - d))) from
      funext fun _ ↦ affineIneqSPPIField_def ..]
    refine ((ineqPackCLM n m).hasFDerivAt.comp z (hprim.prodMk hdual)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w ↦ ?_
    rw [← ineqPack_eta w]
    change ineqPack _ _ = J.toEuclideanLin (ineqPack (ineqPrimal w) (ineqXi w))
    rw [genSaddleMatrix_toEuclideanLin_ineqPack]; congr 1
    · ext i
      simp [yCLM, cCLM, ctCLM, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.mul_assoc]
      ring
    · ext j; simp [yCLM, cCLM, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin]; ring
  · obtain ⟨hG_psd, hG1⟩ := diag_posSemidef_and_le_one_of_mem_Icc (d := fun j : Fin m ↦
      if 0 < y j then (1 : ℝ) else 0) (fun j ↦ by split_ifs <;> constructor <;> norm_num)
    exact genSaddle_weightedLogNormOn_le hc.pos hs.pos hcMin hcMax hkPin hkIin hε
      (Optimization.hessianMatrix_isSymm hf₂) (Matrix.isSymm_diagonal _)
      (Matrix.nonneg_iff_posSemidef.mpr hG_psd) hG1
      (smul_one_le_hessianMatrix_of_isStronglyConvex hc (fun u ↦ hs.differentiable u) hf₂)
      (hessianMatrix_le_smul_one_of_isLSmooth hs hf₂) hC_lo hC_hi

/-- `genSaddleGamma` is monotone non-decreasing in `kPin` on `[0, ∞)`. -/
theorem monotoneOn_genSaddleGamma_kPin {ρ L cMin cMax kIin ε : ℝ}
    (hρ : 0 < ρ) (hL : 0 < L) (hcMin : 0 < cMin) (hcMax : 0 < cMax) (hkIin : 0 < kIin) :
    MonotoneOn (fun kPin ↦ genSaddleGamma ρ L cMin cMax kPin kIin ε) (Set.Ici 0) := by
  intro a ha b _ hab; dsimp only; rw [genSaddleGamma_def, genSaddleGamma_def]
  have hxa : 0 ≤ genSaddleX cMin cMax a kIin := by
    rw [genSaddleX_def]; have : 0 ≤ a := ha; positivity
  have hxm : genSaddleX cMin cMax a kIin ≤ genSaddleX cMin cMax b kIin := by
    rw [genSaddleX_def, genSaddleX_def]; nlinarith
  have hq : genSaddleX cMin cMax a kIin * (genSaddleX cMin cMax a kIin + 2 * L) / ρ ≤
      genSaddleX cMin cMax b kIin * (genSaddleX cMin cMax b kIin + 2 * L) / ρ :=
    div_le_div_of_nonneg_right (mul_le_mul hxm (by linarith) (by positivity) (hxa.trans hxm)) hρ.le
  have hl : (3 * a * kIin * cMin) / (8 * ρ) ≤ (3 * b * kIin * cMin) / (8 * ρ) :=
    div_le_div_of_nonneg_right (by nlinarith [mul_pos hkIin hcMin]) (by positivity)
  exact add_le_add (max_le_max le_rfl (max_le_max (by nlinarith) (by linarith))) le_rfl

/-- `genSaddleGamma` grows unboundedly as `kPin → ∞`. -/
theorem tendsto_genSaddleGamma_kPin_atTop {ρ L cMin cMax kIin ε : ℝ} (hcMax : 0 < cMax) :
    Tendsto (fun kPin ↦ genSaddleGamma ρ L cMin cMax kPin kIin ε) atTop atTop :=
  tendsto_atTop_mono (f := fun kPin ↦ kPin * cMax + ε)
    (fun _ ↦ by rw [genSaddleGamma_def]; exact add_le_add ((le_max_left _ _).trans
      (le_max_right _ _)) le_rfl)
    ((Tendsto.atTop_mul_const hcMax tendsto_id).atTop_add tendsto_const_nhds)

/-- Certified rate `cIn` vanishes as `kPin → ∞` (`sections/inequality_constraints.tex`, line 297).
-/
theorem tendsto_genSaddleCin_kPin_zero {ρ L cMin cMax kIin ε : ℝ}
    (hρ : 0 < ρ) (hL : 0 < L) (hcMin : 0 < cMin) (hcMax : 0 < cMax)
    (hkIin : 0 < kIin) (hε : 0 < ε) :
    Tendsto (fun kPin ↦ genSaddleCin cMin kPin kIin
      (genSaddleGamma ρ L cMin cMax kPin kIin ε)) atTop (𝓝 0) := by
  let K : ℝ := (9 * kIin * cMin * ρ) / (16 * cMax ^ 2)
  have hlim : Tendsto (fun kPin : ℝ ↦ K * (1 / kPin)) atTop (𝓝 0) := by
    simpa only [mul_zero, id_eq] using (tendsto_const_nhds (x := K)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  refine squeeze_zero' (eventually_gt_atTop (0 : ℝ) |>.mono fun kPin hkPin ↦
      (genSaddleCin_pos hcMin hkPin hkIin (genSaddleGamma_pos hkIin hε)).le)
    (eventually_gt_atTop (0 : ℝ) |>.mono fun kPin hkPin ↦ ?_) hlim
  have hx : kPin * cMax ≤ genSaddleX cMin cMax kPin kIin := by
    rw [genSaddleX_def]; linarith [show 0 ≤ (3 * kIin * cMin) / (4 * cMax) by positivity,
      show 0 ≤ kIin * Real.sqrt (cMax / cMin) by positivity]
  have hx0 : 0 ≤ kPin * cMax := by positivity
  have hγ_ge : (2 / 3 : ℝ) * ((kPin * cMax) ^ 2 / ρ) ≤
      genSaddleGamma ρ L cMin cMax kPin kIin ε := by
    rw [genSaddleGamma_def]
    have hsq : (kPin * cMax) ^ 2 ≤
        genSaddleX cMin cMax kPin kIin * (genSaddleX cMin cMax kPin kIin + 2 * L) := by
      rw [sq]; exact mul_le_mul hx (by linarith) hx0 (hx0.trans hx)
    have hdiv := div_le_div_of_nonneg_right hsq hρ.le
    let mT := (2 / 3 : ℝ) * L + (3 * kPin * kIin * cMin) / (8 * ρ) +
      (2 / 3 : ℝ) * (genSaddleX cMin cMax kPin kIin * (genSaddleX cMin cMax kPin kIin + 2 * L) / ρ)
    have hm : (2 / 3 : ℝ) * ((kPin * cMax) ^ 2 / ρ) ≤ mT := by
      dsimp only [mT]; linarith [show 0 ≤ (2 / 3 : ℝ) * L by positivity,
        show 0 ≤ (3 * kPin * kIin * cMin) / (8 * ρ) by positivity]
    linarith [hm.trans ((le_max_right (kPin * cMax) mT).trans (le_max_right kIin _))]
  rw [genSaddleCin_def]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left hγ_ge (by norm_num))).trans_eq
    (by dsimp only [K]; field_simp [hkPin.ne', hcMax.ne', hρ.ne']; ring)

end AffineSPPIContractivity

/-! ### 3. Parameter Identifications with Aug-PDGD and Prox-PDGD (Appendix B) -/

section PrimalDualIdentifications

/-- Qu–Li Augmented Primal–Dual Gradient Dynamics (Appendix B). -/
def quLiAugPDGDField {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (ν η : ℝ) (z : IneqState n m) : IneqState n m :=
  let r := reluVec (ν • (C.toEuclideanLin (ineqPrimal z) - d) + ineqXi z)
  ineqPack (-gradient f (ineqPrimal z) - Cᵀ.toEuclideanLin r) ((η / ν) • (-ineqXi z + r))

theorem quLiAugPDGDField_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin m)) (ν η : ℝ) (z : IneqState n m) :
    quLiAugPDGDField f C d ν η z =
      ineqPack (-gradient f (ineqPrimal z) -
          Cᵀ.toEuclideanLin (reluVec (ν • (C.toEuclideanLin (ineqPrimal z) - d) + ineqXi z)))
        ((η / ν) • (-ineqXi z +
          reluVec (ν • (C.toEuclideanLin (ineqPrimal z) - d) + ineqXi z))) := by rfl

@[simp, grind =] theorem quLiAugPDGDField_ineqPack {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin m)) (ν η : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin m)) :
    quLiAugPDGDField f C d ν η (ineqPack x μ) =
      ineqPack (-gradient f x - Cᵀ.toEuclideanLin (reluVec (ν • (C.toEuclideanLin x - d) + μ)))
        ((η / ν) • (-μ + reluVec (ν • (C.toEuclideanLin x - d) + μ))) := by
  rw [quLiAugPDGDField_def, ineqPrimal_ineqPack, ineqXi_ineqPack]

/-- Identification of Qu–Li Aug-PDGD with affine SPPI under `ν = kPin`, `η = kIin * kPin`. -/
theorem quLiAugPDGDField_eq_affineIneqSPPIField {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin m)) {kPin : ℝ} (hkPin : 0 < kPin)
    (kIin : ℝ) (z : IneqState n m) :
    quLiAugPDGDField f C d kPin (kIin * kPin) z = affineIneqSPPIField f C d kPin kIin z := by
  rw [quLiAugPDGDField_def, affineIneqSPPIField_def, mul_div_cancel_right₀ kIin hkPin.ne',
    add_comm (kPin • (C.toEuclideanLin (ineqPrimal z) - d)) (ineqXi z), smul_add, smul_neg,
    neg_smul]

/-- Metric parameter `κ` of Qu and Li (2019) in SPPI gains (`sections/appendix.tex`, line 408). -/
def quLiKappa (ρ L aMin aMax kPin kIin : ℝ) : ℝ :=
  20 * L * (aMax / aMin) * (max (kPin * aMax / ρ) (L / ρ)) ^ 2 * (max (kIin / L) (L / ρ)) ^ 2

theorem quLiKappa_def (ρ L aMin aMax kPin kIin : ℝ) : quLiKappa ρ L aMin aMax kPin kIin =
    20 * L * (aMax / aMin) * (max (kPin * aMax / ρ) (L / ρ)) ^ 2 *
      (max (kIin / L) (L / ρ)) ^ 2 := by rfl

theorem quLiKappa_pos {ρ L aMin aMax : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    (haMin : 0 < aMin) (haMax : 0 < aMax) (kPin kIin : ℝ) :
    0 < quLiKappa ρ L aMin aMax kPin kIin := by
  rw [quLiKappa_def]
  have h1 := lt_of_lt_of_le (div_pos hL hρ) (le_max_right (kPin * aMax / ρ) (L / ρ))
  have h2 := lt_of_lt_of_le (div_pos hL hρ) (le_max_right (kIin / L) (L / ρ))
  positivity

/-- Qu–Li quadratic Lyapunov metric `P_QL` (Appendix B). -/
def quLiMetricP {n m : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) (kPin kIin κ : ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks ((kPin * kIin * κ) • 1) ((kPin * kIin) • Cᵀ) ((kPin * kIin) • C) (κ • 1)

theorem quLiMetricP_def {n m : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) (kPin kIin κ : ℝ) :
    quLiMetricP C kPin kIin κ = Matrix.fromBlocks ((kPin * kIin * κ) • 1)
      ((kPin * kIin) • Cᵀ) ((kPin * kIin) • C) (κ • 1) := by rfl

/-- Qu–Li exponential convergence rate `c_QL` in SPPI gains (Appendix B). -/
def quLiRateC (ρ L aMin aMax kPin kIin : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((kIin * kPin * aMin ^ 2) /
    (40 * L * aMax * (max (kPin * aMax / ρ) (L / ρ)) ^ 2 * (max (kIin / L) (L / ρ)) ^ 2))

theorem quLiRateC_def (ρ L aMin aMax kPin kIin : ℝ) : quLiRateC ρ L aMin aMax kPin kIin =
    (1 / 2 : ℝ) * ((kIin * kPin * aMin ^ 2) /
      (40 * L * aMax * (max (kPin * aMax / ρ) (L / ρ)) ^ 2 *
        (max (kIin / L) (L / ρ)) ^ 2)) := by rfl

theorem quLiRateC_pos {ρ L aMin aMax kPin kIin : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    (haMin : 0 < aMin) (haMax : 0 < aMax) (hkPin : 0 < kPin) (hkIin : 0 < kIin) :
    0 < quLiRateC ρ L aMin aMax kPin kIin := by
  rw [quLiRateC_def]
  have h1 := lt_of_lt_of_le (div_pos hL hρ) (le_max_right (kPin * aMax / ρ) (L / ρ))
  have h2 := lt_of_lt_of_le (div_pos hL hρ) (le_max_right (kIin / L) (L / ρ))
  positivity

theorem quLiRateC_eq_div_quLiKappa {ρ L aMin aMax : ℝ} (haMin : aMin ≠ 0) (kPin kIin : ℝ) :
    quLiRateC ρ L aMin aMax kPin kIin =
      (kIin * kPin * aMin) / (4 * quLiKappa ρ L aMin aMax kPin kIin) := by
  rw [quLiRateC_def, quLiKappa_def]; field_simp [haMin]; ring

private lemma posDef_fromBlocks_symm₂₂ {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) {D : Matrix n n ℝ} (hD : D.PosDef) :
    (Matrix.fromBlocks A B Bᵀ D).PosDef ↔ (A - B * D⁻¹ * Bᵀ).PosDef := by
  rw [show Matrix.fromBlocks A B Bᵀ D = -Matrix.fromBlocks (-A) (-B) (-B)ᵀ (-D) by
      rw [Matrix.fromBlocks_neg, neg_neg, neg_neg, Matrix.transpose_neg, neg_neg, neg_neg],
    show A - B * D⁻¹ * Bᵀ = -((-A) + (-B) * D⁻¹ * (-B)ᵀ) by
      simp only [Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, neg_neg, sub_eq_add_neg,
        neg_add]]
  exact Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ (-A) (-B) hD

/-- Positive definiteness of the Qu–Li Lyapunov metric `P_QL` (Appendix B). -/
theorem quLiMetricP_posDef {n m : ℕ} [NeZero n]
    {ρ L aMin aMax : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    (hass : Assumption1IneqStrong ρ L aMin aMax f C) {kPin kIin : ℝ}
    (hkPin : 0 < kPin) (hkIin : 0 < kIin) :
    (quLiMetricP C kPin kIin (quLiKappa ρ L aMin aMax kPin kIin)).PosDef := by
  obtain ⟨hc, hs, haMin, haMax, hC_lo, hC_hi⟩ := hass
  have hρ := hc.pos; have hL := hs.pos; have hρL := hc.le_of_isLSmooth hs
  let κ := quLiKappa ρ L aMin aMax kPin kIin
  have hκ : 0 < κ := quLiKappa_pos hρ hL haMin haMax kPin kIin
  rw [quLiMetricP_def, show (kPin * kIin) • C = ((kPin * kIin) • Cᵀ)ᵀ by
    rw [Matrix.transpose_smul, Matrix.transpose_transpose],
    posDef_fromBlocks_symm₂₂ _ _ (Matrix.PosDef.one.smul hκ)]
  by_cases hm : m = 0
  · subst hm
    have hzero : ((kPin * kIin) • Cᵀ) * (κ • (1 : Matrix (Fin 0) (Fin 0) ℝ))⁻¹ *
        ((kPin * kIin) • Cᵀ)ᵀ = 0 := by ext i j; simp [Matrix.mul_apply]
    rw [hzero, sub_zero]; exact Matrix.PosDef.one.smul (by positivity)
  · obtain ⟨j₀⟩ := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)
    have h1_lr : 1 ≤ L / ρ := (one_le_div hρ).mpr hρL
    have h1_aa : 1 ≤ aMax / aMin := (one_le_div haMin).mpr <| by
      simpa [sub_nonneg] using (Matrix.le_iff.mp (hC_lo.trans hC_hi)).diag_nonneg (i := j₀)
    have hM1 : 1 ≤ max (kPin * aMax / ρ) (L / ρ) := h1_lr.trans (le_max_right _ _)
    have hM2 : 1 ≤ max (kIin / L) (L / ρ) := h1_lr.trans (le_max_right _ _)
    have hκ_ge1 : 20 * kPin * aMax ≤ κ := by
      dsimp only [κ]; rw [quLiKappa_def]
      have hsq1 : (kPin * aMax / ρ) * 1 ≤ (max (kPin * aMax / ρ) (L / ρ)) ^ 2 := by
        rw [sq]; exact mul_le_mul (le_max_left _ _) hM1 zero_le_one (by positivity)
      have h1 := mul_le_mul_of_nonneg_left h1_aa (show 0 ≤ 20 * L by positivity)
      have h2 := mul_le_mul (mul_le_mul h1 hsq1 (by positivity) (by positivity))
        (show 1 ≤ (max (kIin / L) (L / ρ)) ^ 2 by nlinarith) zero_le_one (by positivity)
      have h3 : 20 * kPin * aMax ≤ 20 * L * 1 * ((kPin * aMax / ρ) * 1) * 1 := by
        calc 20 * kPin * aMax ≤ (20 * kPin * aMax) * (L / ρ) :=
            le_mul_of_one_le_right (by positivity) h1_lr
          _ = 20 * L * 1 * ((kPin * aMax / ρ) * 1) * 1 := by ring
      exact h3.trans h2
    have hκ_ge2 : 20 * kIin ≤ κ := by
      dsimp only [κ]; rw [quLiKappa_def]
      have hsq2 : (kIin / L) * 1 ≤ (max (kIin / L) (L / ρ)) ^ 2 := by
        rw [sq]; exact mul_le_mul (le_max_left _ _) hM2 zero_le_one (by positivity)
      have h1 := mul_le_mul_of_nonneg_left h1_aa (show 0 ≤ 20 * L by positivity)
      have h2 := mul_le_mul (mul_le_mul h1 (show 1 ≤ (max (kPin * aMax / ρ) (L / ρ)) ^ 2 by
        nlinarith) zero_le_one (by positivity)) hsq2 (by positivity) (by positivity)
      calc 20 * kIin = 20 * L * 1 * 1 * ((kIin / L) * 1) := by field_simp [hL.ne']
        _ ≤ _ := h2
    have hcoef_pos : 0 < kPin * kIin * κ - (kPin * kIin) ^ 2 * κ⁻¹ * aMax := by
      have hmul := mul_le_mul hκ_ge1 hκ_ge2 (by positivity) hκ.le
      have hdiv : (kPin * kIin) * (kPin * kIin * aMax) / κ < kPin * kIin * κ := by
        rw [div_lt_iff₀ hκ]; nlinarith [mul_pos (mul_pos hkPin hkIin) haMax]
      linarith [show (kPin * kIin) ^ 2 * κ⁻¹ * aMax =
        (kPin * kIin) * (kPin * kIin * aMax) / κ by ring]
    have hinv : (κ • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ = κ⁻¹ • 1 := by
      let _ : Invertible κ := invertibleOfNonzero hκ.ne'
      rw [Matrix.inv_smul (1 : Matrix (Fin m) (Fin m) ℝ) κ (by simp), inv_one, invOf_eq_inv]
    have hCtC := transpose_mul_self_le_smul_one_of_mul_transpose_le haMax.le hC_hi
    have hprod : ((kPin * kIin) • Cᵀ) * (κ • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *
        ((kPin * kIin) • Cᵀ)ᵀ = ((kPin * kIin) ^ 2 * κ⁻¹) • (Cᵀ * C) := by
      rw [hinv, Matrix.transpose_smul, Matrix.transpose_transpose]
      ext i j; simp [Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]; ring_nf
    rw [hprod]; refine Matrix.posDef_of_smul_one_le hcoef_pos ?_
    rw [sub_smul]; refine sub_le_sub_left ?_ _
    rw [Matrix.le_iff, show ((kPin * kIin) ^ 2 * κ⁻¹ * aMax) • (1 : Matrix (Fin n) (Fin n) ℝ) -
        ((kPin * kIin) ^ 2 * κ⁻¹) • (Cᵀ * C) =
        ((kPin * kIin) ^ 2 * κ⁻¹) • (aMax • 1 - Cᵀ * C) by ext i j; simp [smul_eq_mul]; ring]
    exact (Matrix.le_iff.mp hCtC).smul (by positivity)

/-- Positive homogeneity of `reluVec` for nonnegative scalars (`γ ≥ 0`). -/
theorem reluVec_smul_of_nonneg {m : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (v : EuclideanSpace ℝ (Fin m)) :
    reluVec (γ • v) = γ • reluVec v := by
  ext j; simp only [reluVec_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← mul_zero γ, ← mul_max_of_nonneg _ _ hγ, mul_zero]

/-- Proximal Augmented Lagrangian Primal–Dual Dynamics (Appendix B). -/
def proxAugPDGDField {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (z : IneqState n m) : IneqState n m :=
  let r := reluVec (C.toEuclideanLin (ineqPrimal z) + γ • ineqXi z - d)
  ineqPack (-gradient f (ineqPrimal z) - (1 / γ) • Cᵀ.toEuclideanLin r) (-γ • ineqXi z + r)

theorem proxAugPDGDField_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin m)) (γ : ℝ) (z : IneqState n m) :
    proxAugPDGDField f C d γ z =
      ineqPack (-gradient f (ineqPrimal z) - (1 / γ) • Cᵀ.toEuclideanLin
          (reluVec (C.toEuclideanLin (ineqPrimal z) + γ • ineqXi z - d)))
        (-γ • ineqXi z + reluVec (C.toEuclideanLin (ineqPrimal z) + γ • ineqXi z - d)) := by rfl

@[simp, grind =] theorem proxAugPDGDField_ineqPack {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin m)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin m)) :
    proxAugPDGDField f C d γ (ineqPack x μ) =
      ineqPack (-gradient f x -
          (1 / γ) • Cᵀ.toEuclideanLin (reluVec (C.toEuclideanLin x + γ • μ - d)))
        (-γ • μ + reluVec (C.toEuclideanLin x + γ • μ - d)) := by
  rw [proxAugPDGDField_def, ineqPrimal_ineqPack, ineqXi_ineqPack]

/-- Identification of Prox-PDGD with affine SPPI under `kPin = 1 / γ` and `kIin = γ`. -/
theorem proxAugPDGDField_eq_affineIneqSPPIField {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 < γ)
    (z : IneqState n m) : proxAugPDGDField f C d γ z = affineIneqSPPIField f C d (1 / γ) γ z := by
  rw [proxAugPDGDField_def, affineIneqSPPIField_def,
    show C.toEuclideanLin (ineqPrimal z) + γ • ineqXi z - d =
      γ • (ineqXi z + (1 / γ) • (C.toEuclideanLin (ineqPrimal z) - d)) by
      rw [smul_add, smul_smul, mul_one_div_cancel hγ.ne', one_smul]; abel,
    reluVec_smul_of_nonneg hγ.le, map_smul, smul_smul, one_div_mul_cancel hγ.ne', one_smul]

end PrimalDualIdentifications

/-! ### 4. Proximal Augmented Lagrangian Contractivity Program and Counterexample (Appendix B) -/

section ProxAugLagrangianContractivity

open scoped Matrix.Norms.L2Operator

/-- Nonlinear constraint function `h(c, α, κ)` (Appendix B). -/
def palRateNLPH (ρ L aMin aMax γ c α κ : ℝ) : ℝ :=
  2 * ρ - max (2 * α - 2 / γ) 0 * aMax - 2 * c - α * κ * (aMax / aMin) *
    (γ ^ 2 * (aMax / aMin) + (L + aMax / γ + 2 * c) ^ 2 +
      2 * γ * (aMax / aMin) * (L + aMax / γ + 2 * c))

theorem palRateNLPH_def (ρ L aMin aMax γ c α κ : ℝ) :
    palRateNLPH ρ L aMin aMax γ c α κ = 2 * ρ - max (2 * α - 2 / γ) 0 * aMax - 2 * c -
      α * κ * (aMax / aMin) * (γ ^ 2 * (aMax / aMin) + (L + aMax / γ + 2 * c) ^ 2 +
        2 * γ * (aMax / aMin) * (L + aMax / γ + 2 * c)) := by rfl

/-- Feasibility predicate for the Prox-PDGD rate program (Appendix B). -/
def palRateNLPFeasible (ρ L aMin aMax γ ε c α κ : ℝ) : Prop :=
  0 ≤ c ∧ 0 ≤ α ∧ 0 ≤ κ ∧ α ≤ min (1 / Real.sqrt aMax - ε) (γ / aMax) ∧
    (2 / 3 : ℝ) ≤ κ ∧ c ≤ ((3 / 4 : ℝ) - 1 / (2 * κ)) * α * aMin ∧
    0 ≤ palRateNLPH ρ L aMin aMax γ c α κ

theorem palRateNLPFeasible_def (ρ L aMin aMax γ ε c α κ : ℝ) :
    palRateNLPFeasible ρ L aMin aMax γ ε c α κ =
      (0 ≤ c ∧ 0 ≤ α ∧ 0 ≤ κ ∧ α ≤ min (1 / Real.sqrt aMax - ε) (γ / aMax) ∧
        (2 / 3 : ℝ) ≤ κ ∧ c ≤ ((3 / 4 : ℝ) - 1 / (2 * κ)) * α * aMin ∧
        0 ≤ palRateNLPH ρ L aMin aMax γ c α κ) := by rfl

@[simp, grind =] theorem palRateNLPFeasible_iff (ρ L aMin aMax γ ε c α κ : ℝ) :
    palRateNLPFeasible ρ L aMin aMax γ ε c α κ ↔
      0 ≤ c ∧ 0 ≤ α ∧ 0 ≤ κ ∧ α ≤ min (1 / Real.sqrt aMax - ε) (γ / aMax) ∧
        (2 / 3 : ℝ) ≤ κ ∧ c ≤ ((3 / 4 : ℝ) - 1 / (2 * κ)) * α * aMin ∧
        0 ≤ palRateNLPH ρ L aMin aMax γ c α κ := by rfl

/-- Contraction metric `P = [[I_n, α Cᵀ], [α C, I_m]]` for Prox-PDGD (Appendix B). -/
def palMetricP {n m : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (α • Cᵀ) (α • C) (1 : Matrix (Fin m) (Fin m) ℝ)

theorem palMetricP_def {n m : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) :
    palMetricP C α = Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (α • Cᵀ) (α • C)
      (1 : Matrix (Fin m) (Fin m) ℝ) := by rfl

/-- Existence and strict positivity (`cStar > 0`, `αStar > 0`) of a global maximizer
`(cStar, αStar, κStar)` for the Prox-PDGD rate NLP (Appendix B). -/
theorem exists_pal_optimal_params {ρ L aMin aMax γ ε : ℝ}
    (hρ : 0 < ρ) (hL : 0 < L) (haMin : 0 < aMin) (haMax : 0 < aMax)
    (hγ : 0 < γ) (hε : ε ∈ Set.Ioo 0 (1 / Real.sqrt aMax)) :
    ∃ cStar αStar κStar : ℝ,
      palRateNLPFeasible ρ L aMin aMax γ ε cStar αStar κStar ∧ 0 < cStar ∧ 0 < αStar ∧
      ∀ c α κ : ℝ, palRateNLPFeasible ρ L aMin aMax γ ε c α κ → c ≤ cStar := by
  let αHi : ℝ := min (1 / Real.sqrt aMax - ε) (γ / aMax)
  have hαHi_pos : 0 < αHi := lt_min (sub_pos.mpr hε.2) (div_pos hγ haMax)
  let B₀ : ℝ := γ ^ 2 * (aMax / aMin) + (L + aMax / γ + 2 * ρ) ^ 2 +
    2 * γ * (aMax / aMin) * (L + aMax / γ + 2 * ρ)
  have hB₀_pos : 0 < B₀ := by dsimp only [B₀]; positivity
  let α₀ : ℝ := min (min αHi (1 / γ)) (ρ / ((aMax / aMin) * B₀ + aMin))
  have hα₀_pos : 0 < α₀ := lt_min (lt_min hαHi_pos (one_div_pos.mpr hγ)) (by positivity)
  let c₀ : ℝ := (1 / 4 : ℝ) * α₀ * aMin
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hfeas₀ : palRateNLPFeasible ρ L aMin aMax γ ε c₀ α₀ 1 := by
    have hα₀_mul : α₀ * ((aMax / aMin) * B₀ + aMin) ≤ ρ :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hc₀_le_ρ : c₀ ≤ ρ := by
      dsimp only [c₀]; nlinarith [mul_pos hα₀_pos (div_pos haMax haMin), hB₀_pos]
    have hα₀_invγ : α₀ ≤ 1 / γ := (min_le_left _ _).trans (min_le_right _ _)
    have h2α₀ : 2 * α₀ ≤ 2 / γ := by
      linarith [mul_le_mul_of_nonneg_left hα₀_invγ zero_le_two, show 2 * (1 / γ) = 2 / γ by ring]
    have hterm_le := add_le_add (pow_le_pow_left₀ (by positivity)
        (show L + aMax / γ + 2 * c₀ ≤ L + aMax / γ + 2 * ρ by linarith) 2)
      (mul_le_mul_of_nonneg_left (show L + aMax / γ + 2 * c₀ ≤ L + aMax / γ + 2 * ρ by linarith)
        (show 0 ≤ 2 * γ * (aMax / aMin) by positivity))
    refine ⟨hc₀_pos.le, hα₀_pos.le, zero_le_one, (min_le_left _ _).trans (min_le_left _ _),
      by norm_num, by dsimp [c₀]; linarith, ?_⟩
    rw [palRateNLPH_def, max_eq_right (by linarith), zero_mul, sub_zero, mul_one]
    have hprod := mul_le_mul_of_nonneg_left (show γ ^ 2 * (aMax / aMin) +
        (L + aMax / γ + 2 * c₀) ^ 2 + 2 * γ * (aMax / aMin) * (L + aMax / γ + 2 * c₀) ≤ B₀ by
      dsimp only [B₀]; linarith) (show 0 ≤ α₀ * (aMax / aMin) by positivity)
    dsimp only [c₀] at *; nlinarith [mul_pos hα₀_pos haMin]
  let αLo : ℝ := (2 * c₀) / (3 * aMin)
  have hαLo_pos : 0 < αLo := by dsimp only [αLo]; positivity
  let κHi : ℝ := (2 * ρ) / (αLo * (aMax / aMin) ^ 2 * γ ^ 2)
  let box : Set (ℝ × ℝ × ℝ) :=
    Set.Icc (c₀ / 2) ρ ×ˢ (Set.Icc αLo αHi ×ˢ Set.Icc (2 / 3 : ℝ) κHi)
  let S : Set (ℝ × ℝ × ℝ) := {p | p ∈ box ∧
    0 ≤ ((3 / 4 : ℝ) - 1 / (2 * max p.2.2 (2 / 3 : ℝ))) * p.2.1 * aMin - p.1 ∧
    0 ≤ palRateNLPH ρ L aMin aMax γ p.1 p.2.1 p.2.2}
  have hmem_S : ∀ c α κ, palRateNLPFeasible ρ L aMin aMax γ ε c α κ → c₀ / 2 ≤ c →
      (c, α, κ) ∈ S := by
    rintro c α κ ⟨hc0, hα0, _, hα_hi, hκ_lo, hc_up, hh⟩ hc_lo
    have hκ_pos : 0 < κ := by linarith
    have hα_ge : αLo ≤ α := by
      have hc_le : c ≤ (3 / 4 : ℝ) * α * aMin :=
        hc_up.trans (by nlinarith [mul_nonneg hα0 haMin.le, show 0 < 1 / (2 * κ) by positivity])
      dsimp only [αLo]; rw [div_le_iff₀ (by positivity)]; linarith
    rw [palRateNLPH_def] at hh
    have hnn_h1 : 0 ≤ max (2 * α - 2 / γ) 0 * aMax := by positivity
    have hnn_sq : 0 ≤ (L + aMax / γ + 2 * c) ^ 2 +
        2 * γ * (aMax / aMin) * (L + aMax / γ + 2 * c) := by positivity
    have hnn_all : 0 ≤ α * κ * (aMax / aMin) * (γ ^ 2 * (aMax / aMin) +
        (L + aMax / γ + 2 * c) ^ 2 + 2 * γ * (aMax / aMin) * (L + aMax / γ + 2 * c)) := by
      positivity
    have hκ_hi : κ ≤ κHi := by
      have hlow : αLo * κ * (aMax / aMin) ^ 2 * γ ^ 2 ≤ α * κ * (aMax / aMin) *
          (γ ^ 2 * (aMax / aMin) + (L + aMax / γ + 2 * c) ^ 2 +
            2 * γ * (aMax / aMin) * (L + aMax / γ + 2 * c)) :=
        (by nlinarith [show 0 ≤ κ * (aMax / aMin) ^ 2 * γ ^ 2 by positivity] :
          αLo * κ * (aMax / aMin) ^ 2 * γ ^ 2 ≤ α * κ * (aMax / aMin) *
            (γ ^ 2 * (aMax / aMin))).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      dsimp only [κHi]; rw [le_div_iff₀ (by positivity)]; linarith
    exact ⟨⟨⟨hc_lo, by linarith⟩, ⟨hα_ge, hα_hi⟩, ⟨hκ_lo, hκ_hi⟩⟩,
      by simp only [max_eq_left hκ_lo]; linarith, by rwa [palRateNLPH_def]⟩
  have hden : Continuous (fun p : ℝ × ℝ × ℝ ↦ 2 * max p.2.2 (2 / 3 : ℝ)) :=
    continuous_const.mul ((continuous_snd.comp continuous_snd).max continuous_const)
  have hcont1 : Continuous (fun p : ℝ × ℝ × ℝ ↦
      ((3 / 4 : ℝ) - 1 / (2 * max p.2.2 (2 / 3 : ℝ))) * p.2.1 * aMin - p.1) :=
    (((continuous_const.sub (continuous_const.div hden fun p ↦ by
        linarith [le_max_right p.2.2 (2 / 3 : ℝ)])).mul
      (continuous_fst.comp continuous_snd)).mul continuous_const).sub continuous_fst
  have hcont2 : Continuous (fun p : ℝ × ℝ × ℝ ↦ palRateNLPH ρ L aMin aMax γ p.1 p.2.1 p.2.2) := by
    simp only [palRateNLPH_def]; fun_prop
  have hS_comp : IsCompact S := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
    ((isClosed_le continuous_const hcont1).inter (isClosed_le continuous_const hcont2))
  obtain ⟨⟨cStar, αStar, κStar⟩, ⟨⟨⟨hc_lo, _⟩, ⟨hα_lo, hα_hi⟩, ⟨hκ_lo, _⟩⟩, hc_up, hh⟩, hp_max⟩ :=
    hS_comp.exists_isMaxOn ⟨(c₀, α₀, 1), hmem_S c₀ α₀ 1 hfeas₀ (by linarith)⟩
      continuous_fst.continuousOn
  simp only [max_eq_left hκ_lo] at hc_up
  have hcStar_ge : c₀ ≤ cStar := hp_max (hmem_S c₀ α₀ 1 hfeas₀ (by linarith))
  have hcStar_pos : 0 < cStar := lt_of_lt_of_le hc₀_pos hcStar_ge
  have hαStar_pos : 0 < αStar := lt_of_lt_of_le hαLo_pos hα_lo
  refine ⟨cStar, αStar, κStar, ⟨hcStar_pos.le, hαStar_pos.le, by linarith, hα_hi, hκ_lo,
    by linarith, hh⟩, hcStar_pos, hαStar_pos, fun c α κ hfeas ↦ ?_⟩
  by_cases hc : c₀ / 2 ≤ c
  · exact hp_max (hmem_S c α κ hfeas hc)
  · linarith

/-- Positive definiteness of `palMetricP C α` whenever `0 ≤ α < 1 / √aMax` and
`C * Cᵀ ≤ aMax • 1`. -/
theorem palMetricP_posDef {n m : ℕ} {C : Matrix (Fin m) (Fin n) ℝ} {aMax α : ℝ}
    (haMax : 0 < aMax) (hα0 : 0 ≤ α) (hα_lt : α < 1 / Real.sqrt aMax)
    (hC_hi : C * Cᵀ ≤ aMax • (1 : Matrix (Fin m) (Fin m) ℝ)) : (palMetricP C α).PosDef := by
  have hmul_lt : α * Real.sqrt aMax < 1 := (lt_div_iff₀ (Real.sqrt_pos.mpr haMax)).mp hα_lt
  have hsq_lt : α ^ 2 * aMax < 1 := by
    calc α ^ 2 * aMax = (α * Real.sqrt aMax) ^ 2 := by rw [mul_pow, Real.sq_sqrt haMax.le]
      _ < 1 ^ 2 := pow_lt_pow_left₀ hmul_lt (by positivity) (by norm_num)
      _ = 1 := one_pow 2
  have hCtC := transpose_mul_self_le_smul_one_of_mul_transpose_le haMax.le hC_hi
  rw [palMetricP_def, show α • C = (α • Cᵀ)ᵀ by
      rw [Matrix.transpose_smul, Matrix.transpose_transpose],
    posDef_fromBlocks_symm₂₂ _ _ Matrix.PosDef.one, inv_one, Matrix.mul_one,
    Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← sq]
  refine Matrix.posDef_of_smul_one_le (show 0 < 1 - α ^ 2 * aMax by linarith) ?_
  rw [sub_smul, one_smul]; refine sub_le_sub_left ?_ _
  rw [Matrix.le_iff, show (α ^ 2 * aMax) • (1 : Matrix (Fin n) (Fin n) ℝ) - α ^ 2 • (Cᵀ * C) =
      α ^ 2 • (aMax • 1 - Cᵀ * C) by ext i j; simp [smul_eq_mul]; ring]
  exact (Matrix.le_iff.mp hCtC).smul (sq_nonneg α)

private lemma l2_opNorm_le_of_nonneg_le_smul {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM0 : 0 ≤ M) {b : ℝ} (hb : 0 ≤ b) (hle : M ≤ b • (1 : Matrix (Fin d) (Fin d) ℝ)) : ‖M‖ ≤ b :=
  (Matrix.l2_opNorm_le_of_le (Matrix.nonneg_iff_posSemidef.mp hM0) hle).trans <| by
    rw [norm_smul, Real.norm_of_nonneg hb]
    exact (mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le hb).trans_eq (mul_one b)

private lemma posSemidef_fromBlocks_iff_schur {m n : Type*} [Finite m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    {D : Matrix n n ℝ} (hD : D.PosDef) :
    (Matrix.fromBlocks A B Bᵀ D).PosSemidef ↔ (A - B * D⁻¹ * Bᵀ).PosSemidef := by
  let _ : Invertible D := hD.isUnit.invertible
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.fromBlocks₂₂ A B

private lemma transpose_mul_self_le_iff_norm_le {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℝ)
    {b : ℝ} (hb : 0 ≤ b) : Aᵀ * A ≤ (b ^ 2) • (1 : Matrix (Fin s) (Fin s) ℝ) ↔
      ∀ x : EuclideanSpace ℝ (Fin s), ‖A.toEuclideanLin x‖ ≤ b * ‖x‖ := by
  rw [Matrix.le_iff_forall_inner_toEuclideanLin_le
    (by rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_transpose])
    (by rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul,
      Matrix.transpose_one])]
  refine forall_congr' fun x ↦ ?_
  rw [show (Aᵀ * A).toEuclideanLin x = Aᵀ.toEuclideanLin (A.toEuclideanLin x) by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply],
    ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq, map_smul, LinearMap.smul_apply,
    inner_smul_right, show (1 : Matrix (Fin s) (Fin s) ℝ).toEuclideanLin x = x by
      simp [Matrix.toEuclideanLin], real_inner_self_eq_norm_sq, ← mul_pow]
  exact ⟨fun h ↦ (abs_le_of_sq_le_sq' h (mul_nonneg hb (norm_nonneg x))).2,
    fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2⟩

/-- **Schur-complement LMI for Prox-PDGD** (Theorem B.1). -/
theorem pal_lmi {n m : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin m) (Fin m) ℝ} {ρ L aMin aMax γ ε c α κ : ℝ}
    (hρ : 0 < ρ) (hL : 0 < L) (haMin : 0 < aMin) (haMax : 0 < aMax) (hγ : 0 < γ)
    (hfeas : palRateNLPFeasible ρ L aMin aMax γ ε c α κ) (hα : 0 < α)
    (hB_symm : B.IsSymm) (hG_symm : G.IsSymm) (hG0 : 0 ≤ G) (hG1 : G ≤ 1)
    (hB_lo : ρ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ B)
    (hB_hi : B ≤ L • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hC_lo : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ C * Cᵀ)
    (hC_hi : C * Cᵀ ≤ aMax • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    let J := genSaddleMatrix B C G (1 / γ) γ; let P := palMetricP C α
    Jᵀ * P + P * J ≤ -(2 * c) • P := by
  intro J P; obtain ⟨hc0, _, _, hα_up, hκ_lo, hc_up, hh⟩ := hfeas
  have hκ_pos : 0 < κ := by linarith
  have hα_gam : α ≤ γ / aMax := hα_up.trans (min_le_right _ _)
  have hG_psd : G.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hG0
  have hCGC_psd : (Cᵀ * G * C).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hG_psd.conjTranspose_mul_mul_same C
  have hCtC_hi := transpose_mul_self_le_smul_one_of_mul_transpose_le haMax.le hC_hi
  have hG1' : G ≤ (1 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by simpa only [one_smul] using hG1
  have hCGC_le : Cᵀ * G * C ≤ Cᵀ * C := by
    simpa only [one_smul] using transpose_mul_mul_le_smul_transpose_mul hG1' C
  have hCGC_hi : Cᵀ * G * C ≤ aMax • (1 : Matrix (Fin n) (Fin n) ℝ) := hCGC_le.trans hCtC_hi
  let M₁ : Matrix (Fin n) (Fin n) ℝ := B + (1 / γ) • (Cᵀ * G * C) - (2 * c) • 1
  let Q₁₁ : Matrix (Fin n) (Fin n) ℝ :=
    (2 : ℝ) • B + (2 / γ - 2 * α) • (Cᵀ * G * C) - (2 * c) • 1
  let Q₁₂ : Matrix (Fin n) (Fin m) ℝ := α • (M₁ * Cᵀ + γ • (Cᵀ * (1 - G)))
  let Q₂₂ : Matrix (Fin m) (Fin m) ℝ :=
    α • ((C * Cᵀ) * G + G * (C * Cᵀ)) + (2 * γ) • (1 - G) - (2 * c) • 1
  have hCGC_symm : (Cᵀ * G * C).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hG_symm.eq,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  have hM₁_symm : M₁.IsSymm :=
    (hB_symm.add (hCGC_symm.smul (1 / γ))).sub (Matrix.isSymm_one.smul (2 * c))
  have htrQ : Q₁₂ᵀ = α • (C * M₁ + γ • ((1 - G) * C)) := by
    dsimp only [Q₁₂]; rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, hM₁_symm.eq, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_sub, Matrix.transpose_one, hG_symm.eq, Matrix.transpose_transpose]
  have hQ_eq : -(2 * c) • P - (Jᵀ * P + P * J) = Matrix.fromBlocks Q₁₁ Q₁₂ Q₁₂ᵀ Q₂₂ := by
    dsimp only [J, P]
    rw [sub_eq_add_neg, genSaddleMatrix_def, palMetricP_def, mul_one_div_cancel hγ.ne', one_smul,
      Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_add, Matrix.fromBlocks_neg, Matrix.fromBlocks_smul,
      Matrix.fromBlocks_add, htrQ,
      show (-B - (1 / γ) • (Cᵀ * G * C))ᵀ = -B - (1 / γ) • (Cᵀ * G * C) by
        rw [Matrix.transpose_sub, Matrix.transpose_neg, hB_symm.eq, Matrix.transpose_smul,
          hCGC_symm.eq],
      show (G * C)ᵀ = Cᵀ * G by rw [Matrix.transpose_mul, hG_symm.eq],
      show (-(Cᵀ * G))ᵀ = -(G * C) by
        rw [Matrix.transpose_neg, Matrix.transpose_mul, hG_symm.eq, Matrix.transpose_transpose],
      show (-(γ • (1 - G)))ᵀ = -(γ • (1 - G)) by
        rw [Matrix.transpose_neg, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one,
          hG_symm.eq]]
    congr 1 <;> {
      ext i j
      simp only [Q₁₁, Q₁₂, Q₂₂, M₁, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
        Matrix.smul_apply, Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_assoc, smul_eq_mul]
      ring }
  have hQ₁₁_lo : (2 * ρ - max (2 * α - 2 / γ) 0 * aMax - 2 * c) •
      (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Q₁₁ := by
    have h2B : (2 * ρ) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ (2 : ℝ) • B := by
      rw [Matrix.le_iff] at hB_lo ⊢
      simpa only [smul_sub, smul_smul] using hB_lo.smul (by norm_num : (0 : ℝ) ≤ 2)
    have hmid : (-(max (2 * α - 2 / γ) 0 * aMax)) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
        (2 / γ - 2 * α) • (Cᵀ * G * C) := by
      by_cases hpos : 0 ≤ 2 * α - 2 / γ
      · rw [max_eq_left hpos, Matrix.le_iff,
          show (2 / γ - 2 * α) • (Cᵀ * G * C) - (-((2 * α - 2 / γ) * aMax)) •
              (1 : Matrix (Fin n) (Fin n) ℝ) = (2 * α - 2 / γ) • (aMax • 1 - Cᵀ * G * C) by
            ext i j; simp [smul_eq_mul]; ring]
        exact (Matrix.le_iff.mp hCGC_hi).smul hpos
      · rw [max_eq_right (lt_of_not_ge hpos).le, zero_mul, neg_zero, zero_smul, Matrix.le_iff,
          sub_zero]
        exact hCGC_psd.smul (by linarith [lt_of_not_ge hpos])
    exact (show (2 * ρ - max (2 * α - 2 / γ) 0 * aMax - 2 * c) • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (2 * ρ) • 1 + (-(max (2 * α - 2 / γ) 0 * aMax)) • 1 - (2 * c) • 1 by
      ext i j; simp [smul_eq_mul]; ring).trans_le (sub_le_sub_right (add_le_add h2B hmid) _)
  by_cases hm : m = 0
  · subst hm
    have hQ₂₂_0 : Q₂₂.PosDef := ⟨Matrix.isHermitian_iff_isSymm.mpr
      (Matrix.IsSymm.ext fun i ↦ Fin.elim0 i), fun x hx ↦ False.elim (hx (Subsingleton.elim x 0))⟩
    have hz0 : Q₁₂ * Q₂₂⁻¹ * Q₁₂ᵀ = 0 := by ext i j; simp [Matrix.mul_apply]
    rw [Matrix.le_iff, hQ_eq, posSemidef_fromBlocks_iff_schur Q₁₁ Q₁₂ hQ₂₂_0, hz0, sub_zero]
    rw [palRateNLPH_def] at hh
    have hnn : 0 ≤ 2 * ρ - max (2 * α - 2 / γ) 0 * aMax - 2 * c := by
      linarith [show 0 ≤ α * κ * (aMax / aMin) * (γ ^ 2 * (aMax / aMin) +
        (L + aMax / γ + 2 * c) ^ 2 + 2 * γ * (aMax / aMin) * (L + aMax / γ + 2 * c)) by positivity]
    exact Matrix.nonneg_iff_posSemidef.mp
      ((Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul hnn)).trans hQ₁₁_lo)
  · obtain ⟨j₀⟩ := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)
    have h1_aa : 1 ≤ aMax / aMin := (one_le_div haMin).mpr <| by
      simpa [sub_nonneg] using (Matrix.le_iff.mp (hC_lo.trans hC_hi)).diag_nonneg (i := j₀)
    have hQ₂₂_lo : ((α * aMin) / κ) • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ Q₂₂ := by
      have hql := quLi_lemma_six (Matrix.posDef_of_smul_one_le haMin hC_lo).posSemidef hG_symm
        hG0 hG1 hC_hi
      have h1 : ((3 / 2 : ℝ) * aMin) • (1 : Matrix (Fin m) (Fin m) ℝ) ≤
          (3 / 2 : ℝ) • (C * Cᵀ) := by
        rw [Matrix.le_iff] at hC_lo ⊢
        simpa only [smul_sub, smul_smul] using hC_lo.smul (by norm_num : (0 : ℝ) ≤ 3 / 2)
      have h2 := h1.trans hql
      have hα_ql : ((3 / 2 : ℝ) * α * aMin) • (1 : Matrix (Fin m) (Fin m) ℝ) ≤
          α • ((C * Cᵀ) * G + G * (C * Cᵀ) + (2 * aMax) • (1 - G)) := by
        rw [Matrix.le_iff] at h2 ⊢
        simpa only [smul_sub, smul_smul, show α * ((3 / 2 : ℝ) * aMin) =
          (3 / 2 : ℝ) * α * aMin by ring] using h2.smul hα.le
      have hgam_mat : α • ((C * Cᵀ) * G + G * (C * Cᵀ) + (2 * aMax) • (1 - G)) ≤
          α • ((C * Cᵀ) * G + G * (C * Cᵀ)) + (2 * γ) • (1 - G) := by
        rw [smul_add, smul_smul, add_le_add_iff_left, Matrix.le_iff, ← sub_smul]
        exact (Matrix.le_iff.mp hG1).smul (by linarith [(le_div_iff₀ haMax).mp hα_gam])
      have h2c : 2 * c ≤ ((3 / 2 : ℝ) - 1 / κ) * (α * aMin) := by
        calc 2 * c ≤ 2 * (((3 / 4 : ℝ) - 1 / (2 * κ)) * α * aMin) := by linarith
          _ = ((3 / 2 : ℝ) - 1 / κ) * (α * aMin) := by field_simp [hκ_pos.ne']; ring
      rw [sub_mul, one_div_mul_eq_div] at h2c
      refine (show ((α * aMin) / κ) • (1 : Matrix (Fin m) (Fin m) ℝ) ≤
          ((3 / 2 : ℝ) * α * aMin - 2 * c) • 1 by
        rw [Matrix.le_iff, ← sub_smul]; exact Matrix.PosSemidef.one.smul (by linarith)).trans ?_
      rw [sub_smul]; exact sub_le_sub_right (hα_ql.trans hgam_mat) _
    have hQ₂₂_pd : Q₂₂.PosDef := Matrix.posDef_of_smul_one_le (by positivity) hQ₂₂_lo
    have hQ₂₂_inv : Q₂₂⁻¹ ≤ (κ / (α * aMin)) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      simpa only [inv_div] using inv_le_smul_one_of_smul_one_le (by positivity) hQ₂₂_lo
    let S : ℝ := L + aMax / γ + 2 * c
    have hS_pos : 0 < S := by dsimp only [S]; positivity
    have hnorm_M₁ : ‖M₁‖ ≤ S := by
      have hB0 : 0 ≤ B :=
        (Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul hρ.le)).trans hB_lo
      have hsum0 : 0 ≤ B + (1 / γ) • (Cᵀ * G * C) := add_nonneg hB0
        (Matrix.nonneg_iff_posSemidef.mpr (hCGC_psd.smul (show (0 : ℝ) ≤ 1 / γ by positivity)))
      have hsum_hi : B + (1 / γ) • (Cᵀ * G * C) ≤ (L + aMax / γ) • 1 := by
        rw [add_smul]; refine add_le_add hB_hi ?_
        rw [Matrix.le_iff, show (aMax / γ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
            (1 / γ) • (Cᵀ * G * C) = (1 / γ) • (aMax • 1 - Cᵀ * G * C) by
          ext i j; simp [smul_eq_mul, div_eq_inv_mul]; ring]
        exact (Matrix.le_iff.mp hCGC_hi).smul (by positivity)
      have hn1 := l2_opNorm_le_of_nonneg_le_smul hsum0 (by positivity) hsum_hi
      have hn2 : ‖(2 * c) • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 2 * c := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (by positivity)).trans_eq
          (mul_one _)
      exact (norm_sub_le _ _).trans (add_le_add hn1 hn2)
    have hC_vec := (transpose_mul_self_le_iff_norm_le C (Real.sqrt_nonneg aMax)).mp
      (by rwa [Real.sq_sqrt haMax.le])
    have hnorm_1G : ‖(1 : Matrix (Fin m) (Fin m) ℝ) - G‖ ≤ 1 :=
      l2_opNorm_le_of_nonneg_le_smul (Matrix.nonneg_iff_posSemidef.mpr (Matrix.le_iff.mp hG1))
        zero_le_one (by rw [one_smul, Matrix.le_iff, sub_sub_cancel]; exact hG_psd)
    have hQ₁₂_sq : Q₁₂ * Q₁₂ᵀ ≤ (α ^ 2 * aMax * (γ + S) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [show Q₁₂ * Q₁₂ᵀ = (Q₁₂ᵀ)ᵀ * Q₁₂ᵀ by rw [Matrix.transpose_transpose],
        show α ^ 2 * aMax * (γ + S) ^ 2 = (α * Real.sqrt aMax * (γ + S)) ^ 2 by
          rw [mul_pow, mul_pow, Real.sq_sqrt haMax.le]]
      refine (transpose_mul_self_le_iff_norm_le Q₁₂ᵀ (by positivity)).mpr fun x ↦ ?_
      rw [htrQ, map_smul, LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg hα.le,
        map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]
      have hv1 : ‖(C * M₁).toEuclideanLin x‖ ≤ Real.sqrt aMax * S * ‖x‖ := by
        rw [Matrix.mul_toEuclideanLin_apply]
        exact (hC_vec _).trans ((mul_le_mul_of_nonneg_left
          ((Matrix.norm_toEuclideanLin_le M₁ x).trans
            (mul_le_mul_of_nonneg_right hnorm_M₁ (norm_nonneg x)))
          (Real.sqrt_nonneg _)).trans_eq (by ring))
      have hv2 : ‖γ • ((1 - G) * C).toEuclideanLin x‖ ≤ γ * (Real.sqrt aMax * ‖x‖) := by
        rw [norm_smul, Real.norm_of_nonneg hγ.le, Matrix.mul_toEuclideanLin_apply]
        exact mul_le_mul_of_nonneg_left ((Matrix.norm_toEuclideanLin_le (1 - G) _).trans
          (((mul_le_mul_of_nonneg_right hnorm_1G (norm_nonneg _)).trans_eq (one_mul _)).trans
            (hC_vec x))) hγ.le
      exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hv1 hv2))
        hα.le).trans_eq (by ring)
    have hquad_up : Q₁₂ * Q₂₂⁻¹ * Q₁₂ᵀ ≤
        (α * κ * (aMax / aMin) * (γ ^ 2 * (aMax / aMin) + S ^ 2 + 2 * γ * (aMax / aMin) * S)) •
          (1 : Matrix (Fin n) (Fin n) ℝ) := by
      have h1 : Q₁₂ * Q₂₂⁻¹ * Q₁₂ᵀ ≤ (κ / (α * aMin)) • (Q₁₂ * Q₁₂ᵀ) := by
        simpa only [Matrix.transpose_transpose] using
          transpose_mul_mul_le_smul_transpose_mul hQ₂₂_inv Q₁₂ᵀ
      have h2 : (κ / (α * aMin)) • (Q₁₂ * Q₁₂ᵀ) ≤
          ((κ / (α * aMin)) * (α ^ 2 * aMax * (γ + S) ^ 2)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        rw [Matrix.le_iff] at hQ₁₂_sq ⊢
        simpa only [smul_sub, smul_smul] using
          hQ₁₂_sq.smul (show (0 : ℝ) ≤ κ / (α * aMin) by positivity)
      have hgs : (γ + S) ^ 2 ≤ γ ^ 2 * (aMax / aMin) + S ^ 2 + 2 * γ * (aMax / aMin) * S := by
        linarith [mul_le_mul_of_nonneg_left h1_aa (sq_nonneg γ),
          mul_le_mul_of_nonneg_left h1_aa (show 0 ≤ 2 * γ * S by positivity),
          show (γ + S) ^ 2 = γ ^ 2 + S ^ 2 + 2 * γ * S by ring]
      have hcoef_le : (κ / (α * aMin)) * (α ^ 2 * aMax * (γ + S) ^ 2) ≤
          α * κ * (aMax / aMin) * (γ ^ 2 * (aMax / aMin) + S ^ 2 + 2 * γ * (aMax / aMin) * S) := by
        rw [show (κ / (α * aMin)) * (α ^ 2 * aMax * (γ + S) ^ 2) =
          α * κ * (aMax / aMin) * (γ + S) ^ 2 by field_simp [hα.ne', haMin.ne']]
        exact mul_le_mul_of_nonneg_left hgs (by positivity)
      refine (h1.trans h2).trans ?_
      rw [Matrix.le_iff, ← sub_smul]; exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hcoef_le)
    rw [Matrix.le_iff, hQ_eq, posSemidef_fromBlocks_iff_schur Q₁₁ Q₁₂ hQ₂₂_pd]
    have hdiff_lo := sub_le_sub hQ₁₁_lo hquad_up
    rw [← sub_smul] at hdiff_lo; rw [palRateNLPH_def] at hh
    exact Matrix.nonneg_iff_posSemidef.mp
      ((Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul hh)).trans hdiff_lo)

/-- Weighted logarithmic-norm bound `weightedLogNormOn (palMetricP C α) J ≤ -c` for Prox-PDGD. -/
theorem pal_weightedLogNormOn_le {n m : ℕ} [NeZero n]
    {B : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin m) (Fin m) ℝ} {ρ L aMin aMax γ ε c α κ : ℝ}
    (hρ : 0 < ρ) (hL : 0 < L) (haMin : 0 < aMin) (haMax : 0 < aMax) (hγ : 0 < γ) (hε : 0 < ε)
    (hfeas : palRateNLPFeasible ρ L aMin aMax γ ε c α κ) (hα : 0 < α)
    (hB_symm : B.IsSymm) (hG_symm : G.IsSymm) (hG0 : 0 ≤ G) (hG1 : G ≤ 1)
    (hB_lo : ρ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ B)
    (hB_hi : B ≤ L • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hC_lo : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ C * Cᵀ)
    (hC_hi : C * Cᵀ ≤ aMax • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    weightedLogNormOn (palMetricP C α) (genSaddleMatrix B C G (1 / γ) γ) ≤ -c := by
  have hP := palMetricP_posDef haMax hα.le
    (lt_of_le_of_lt (hfeas.2.2.2.1.trans (min_le_left _ _)) (by linarith)) hC_hi
  have hlmi := pal_lmi hρ hL haMin haMax hγ hfeas hα hB_symm hG_symm hG0 hG1 hB_lo hB_hi
    hC_lo hC_hi
  exact (lmi_iff_weightedLogNormOn_le hP _ (-c)).mp (by simpa only [mul_neg, neg_smul] using hlmi)

/-- **Contractivity of Proximal Augmented Lagrangian Primal–Dual Dynamics**
(Theorem B.1, repaired under `Assumption1IneqStrong`). -/
theorem contractivity_pal {n m : ℕ}
    {ρ L aMin aMax : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    (hass : Assumption1IneqStrong ρ L aMin aMax f C) (d : EuclideanSpace ℝ (Fin m))
    {γ ε : ℝ} (hγ : 0 < γ) (hε : ε ∈ Set.Ioo 0 (1 / Real.sqrt aMax)) :
    ∃ cStar αStar κStar : ℝ,
      palRateNLPFeasible ρ L aMin aMax γ ε cStar αStar κStar ∧ 0 < cStar ∧ 0 < αStar ∧
      (∀ c α κ : ℝ, palRateNLPFeasible ρ L aMin aMax γ ε c α κ → c ≤ cStar) ∧
      (palMetricP C αStar).PosDef ∧
      ∀ z₁ z₂ : ℝ → IneqState n m,
        (∀ t ≥ 0, HasDerivWithinAt z₁ (proxAugPDGDField f C d γ (z₁ t)) (Set.Ici 0) t) →
        (∀ t ≥ 0, HasDerivWithinAt z₂ (proxAugPDGDField f C d γ (z₂ t)) (Set.Ici 0) t) →
        ∀ t ≥ 0, (palMetricP C αStar).weightedNorm (z₁ t - z₂ t) ≤
          (palMetricP C αStar).weightedNorm (z₁ 0 - z₂ 0) * Real.exp (-cStar * t) := by
  obtain ⟨hc, hs, haMin, haMax, hC_lo, hC_hi⟩ := hass
  obtain ⟨cStar, αStar, κStar, hfeas, hcStar, hαStar, hopt⟩ :=
    exists_pal_optimal_params hc.pos hs.pos haMin haMax hγ hε
  have hP := palMetricP_posDef haMax hαStar.le
    (lt_of_le_of_lt (hfeas.2.2.2.1.trans (min_le_left _ _)) (by linarith [hε.1])) hC_hi
  refine ⟨cStar, αStar, κStar, hfeas, hcStar, hαStar, hopt, hP, fun z₁ z₂ hz₁ hz₂ ↦ ?_⟩
  refine weightedNorm_sub_le_exp_of_inner_le_general hP cStar hz₁ hz₂ fun u v ↦ ?_
  rw [proxAugPDGDField_eq_affineIneqSPPIField f C d hγ u,
    proxAugPDGDField_eq_affineIneqSPPIField f C d hγ v]
  obtain ⟨B, G, hB_symm, hB_lo, hB_hi, hG_symm, hG0, hG1, hsec⟩ :=
    exists_genSaddle_secant_affineIneqSPPIField hc hs C d (1 / γ) γ u v
  have hlmi := pal_lmi hc.pos hs.pos haMin haMax hγ hfeas hαStar hB_symm hG_symm hG0 hG1
    hB_lo hB_hi hC_lo hC_hi
  have hinner := (lmi_iff_forall_inner_le (Matrix.isHermitian_iff_isSymm.mp hP.isHermitian)
    (genSaddleMatrix B C G (1 / γ) γ) (-cStar)).mp (by simpa only [mul_neg, neg_smul] using hlmi)
  rw [hsec, ← Matrix.mul_toEuclideanLin_apply, Matrix.weightedNorm_sq_of_posSemidef hP.posSemidef]
  exact hinner (u - v)

/-- **Assumption cross-reference counterexample (Theorem B.1)**: under literal
Assumption 3.1 (`f = 0`, `C = [[1]]`, `d = [1]`, Slater at `x = 0`), `proxAugPDGDField`
admits distinct constant solutions that fail to contract for every `P.PosDef` and `c > 0`. -/
theorem exists_pal_not_contracting_under_ass1_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (C : Matrix (Fin 1) (Fin 1) ℝ) (d : EuclideanSpace ℝ (Fin 1)),
      ConvexOn ℝ Set.univ f ∧ ContDiff ℝ 1 f ∧
      (∀ j, ConvexOn ℝ Set.univ (fun x ↦ affineIneqMap C d x j)) ∧
      ContDiff ℝ 1 (affineIneqMap C d) ∧
      (∃ xBar : EuclideanSpace ℝ (Fin 1), ∀ j, affineIneqMap C d xBar j < 0) ∧ C * Cᵀ = 1 ∧
      ∀ γ > 0, ∃ z₁ z₂ : ℝ → IneqState 1 1,
        z₁ 0 ≠ z₂ 0 ∧
        (∀ t ≥ 0, HasDerivWithinAt z₁ (proxAugPDGDField f C d γ (z₁ t)) (Set.Ici 0) t) ∧
        (∀ t ≥ 0, HasDerivWithinAt z₂ (proxAugPDGDField f C d γ (z₂ t)) (Set.Ici 0) t) ∧
        ∀ (P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (c : ℝ), P.PosDef → 0 < c →
          ¬ (P.weightedNorm (z₁ 1 - z₂ 1) ≤
            P.weightedNorm (z₁ 0 - z₂ 0) * Real.exp (-c * 1)) := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  let C : Matrix (Fin 1) (Fin 1) ℝ := 1
  let d : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  refine ⟨f, C, d, convexOn_const 0 convex_univ, contDiff_const, ?_, ?_, ?_, by simp [C], ?_⟩
  · intro j; fin_cases j; change ConvexOn ℝ Set.univ (fun x ↦ affineIneqMap C d x 0)
    rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ affineIneqMap C d x 0) =
      fun x ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x + (-1 : ℝ) by
      ext x; simp [affineIneqMap_def, C, d, Matrix.toEuclideanLin]; ring]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toLinearMap.convexOn convex_univ).add_const _
  · rw [show affineIneqMap C d = fun x ↦ x - d by ext x j; simp [affineIneqMap_def, C,
      Matrix.toEuclideanLin]]
    exact contDiff_id.sub contDiff_const
  · exact ⟨0, fun j ↦ by fin_cases j; simp [affineIneqMap_def, C, d]⟩
  · intro γ _
    let x₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    let p₁ : IneqState 1 1 := ineqPack 0 0; let p₂ : IneqState 1 1 := ineqPack x₂ 0
    have heq_pt : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ≤ 1 →
        proxAugPDGDField f C d γ (ineqPack x 0) = 0 := fun x hx ↦ by
      have hr0 : reluVec (C.toEuclideanLin x + γ • (0 : EuclideanSpace ℝ (Fin 1)) - d) = 0 := by
        ext j; fin_cases j
        simp only [reluVec_apply, C, d, smul_zero, add_zero, Matrix.toEuclideanLin,
          Matrix.toLpLin_one, LinearMap.id_apply, PiLp.sub_apply]
        exact max_eq_right (by change x 0 - 1 ≤ 0; linarith)
      rw [proxAugPDGDField_ineqPack, (hasGradientAt_const x (0 : ℝ)).gradient, hr0]; simp
    refine ⟨fun _ ↦ p₁, fun _ ↦ p₂, ?_, fun t _ ↦ ?_, fun t _ ↦ ?_, fun P c hP hc hle ↦ ?_⟩
    · intro h; have h0 := congrArg (fun w : IneqState 1 1 ↦ w (Sum.inl 0)) h
      simp [p₁, p₂, x₂] at h0
    · dsimp only [p₁]; rw [heq_pt 0 zero_le_one]; exact hasDerivWithinAt_const t (Set.Ici 0) _
    · dsimp only [p₂]; rw [heq_pt x₂ (by change (1 / 2 : ℝ) ≤ 1; norm_num)]
      exact hasDerivWithinAt_const t (Set.Ici 0) _
    · have hne : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        have h0 := congrArg (fun w : IneqState 1 1 ↦ w (Sum.inl 0)) h; simp [p₁, p₂, x₂] at h0
      have hwn_pos : 0 < P.weightedNorm (p₁ - p₂) := lt_of_le_of_ne
        (Matrix.weightedNorm_nonneg P (p₁ - p₂))
        (Ne.symm ((Matrix.weightedNorm_eq_zero_iff_of_posDef hP).not.mpr hne))
      nlinarith [Real.exp_lt_one_iff.mpr (show -c * 1 < 0 by linarith)]

end ProxAugLagrangianContractivity

/-! ### 5. Concrete Non-Vacuity Witness -/

section ConcreteWitness

private lemma norm_sq_fin2 (y : EuclideanSpace ℝ (Fin 2)) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]

private lemma hasGradientAt_witnessQuad (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * ‖y‖ ^ 2 + (1 / 2 : ℝ) * (y 0 + y 1) ^ 2)
      (WithLp.toLp 2 ![2 * x 0 + x 1, x 0 + 2 * x 1]) x := by
  rw [hasGradientAt_iff_hasFDerivAt, show (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * ‖y‖ ^ 2 + (1 / 2 : ℝ) * (y 0 + y 1) ^ 2) =
      fun y ↦ (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) + (1 / 2 : ℝ) * (y 0 + y 1) ^ 2 by
    ext y; rw [norm_sq_fin2]]
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
  exact ((((hp0.pow 2).add (hp1.pow 2)).const_mul (1 / 2 : ℝ)).add
    (((hp0.add hp1).pow 2).const_mul (1 / 2 : ℝ))).congr_fderiv
      (by ext v; simp [PiLp.inner_apply, Fin.sum_univ_two]; ring)

/-- Concrete non-vacuity witness (`n = 2, m = 1`) for `pi_spf_ineq_affine_contractivity`,
`quLiAugPDGDField_eq_affineIneqSPPIField`, `proxAugPDGDField_eq_affineIneqSPPIField`, and
`contractivity_pal` on `f(x) = (1/2)‖x‖² + (1/2)(x₀ + x₁)²` with active constraint
`x₀ + x₁ ≤ -2` and unique KKT equilibrium `x⋆ = (-1, -1)`, `ξ⋆ = 3 > 0`. -/
theorem affine_ineq_contractivity_witness_fin2_fin1 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
      (1 / 2 : ℝ) * ‖y‖ ^ 2 + (1 / 2 : ℝ) * (y 0 + y 1) ^ 2
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let d : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-2]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
    let ξStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3]
    let γ := genSaddleGamma 1 3 2 2 1 1 1
    let cIn := genSaddleCin 2 1 1 γ; let P := genSaddleMetricP C 1 1 γ
    Assumption1IneqStrong 1 3 2 2 f C ∧ 0 < cIn ∧ P.PosDef ∧
      affineIneqSPPIField f C d 1 1 (ineqPack xStar ξStar) = 0 ∧
      IsKKT f (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 0))
        (affineIneqMap C d) xStar 0 ξStar ∧
      quLiAugPDGDField f C d 1 1 (ineqPack xStar ξStar) =
        affineIneqSPPIField f C d 1 1 (ineqPack xStar ξStar) ∧
      proxAugPDGDField f C d 1 (ineqPack xStar ξStar) =
        affineIneqSPPIField f C d 1 1 (ineqPack xStar ξStar) ∧
      ∃ cStar αStar κStar : ℝ,
        palRateNLPFeasible 1 3 2 2 1 (1 / 4) cStar αStar κStar ∧
        0 < cStar ∧ (palMetricP C αStar).PosDef := by
  intro f C d xStar ξStar γ cIn P
  have hsc : IsStronglyConvex 1 f := by
    rw [isStronglyConvex_iff_convex_sub]; refine ⟨one_pos, ?_⟩
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ f y - 1 / 2 * ‖y‖ ^ 2) =
      (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) ∘ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap by ext y; simp [f]]
    exact ((Even.convexOn_pow (by decide : Even 2)).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp_linearMap _
  have hsm : IsLSmooth 3 f := by
    rw [isLSmooth_iff, TauCeti.hasLipschitzGrad_iff]
    have hg : ∀ y, gradient f y = WithLp.toLp 2 ![2 * y 0 + y 1, y 0 + 2 * y 1] :=
      fun y ↦ (hasGradientAt_witnessQuad y).gradient
    refine ⟨by norm_num, by norm_num, fun y ↦ by rw [hg y]; exact (hasGradientAt_witnessQuad
      y).hasFDerivAt, fun x y ↦ ?_⟩
    rw [hg x, hg y]
    have hsq : ‖WithLp.toLp 2 ![2 * x 0 + x 1, x 0 + 2 * x 1] -
        WithLp.toLp 2 ![2 * y 0 + y 1, y 0 + 2 * y 1]‖ ^ 2 ≤ (3 * ‖x - y‖) ^ 2 := by
      rw [norm_sq_fin2, mul_pow, norm_sq_fin2]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg ((x 0 - y 0) - (x 1 - y 1))]
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hCCt : C * Cᵀ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [C, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hass : Assumption1IneqStrong 1 3 2 2 f C :=
    ⟨hsc, hsm, by norm_num, by norm_num, le_of_eq hCCt.symm, le_of_eq hCCt⟩
  obtain ⟨_, hcIn, hP, _⟩ := pi_spf_ineq_affine_contractivity hass d one_pos one_pos one_pos
  have heq0 : affineIneqSPPIField f C d 1 1 (ineqPack xStar ξStar) = 0 := by
    have hgx : gradient f xStar = WithLp.toLp 2 ![-3, -3] := by
      rw [(hasGradientAt_witnessQuad xStar).gradient]
      ext i; fin_cases i <;> simp [xStar] <;> norm_num
    have hCx : C.toEuclideanLin xStar - d = 0 := by
      ext j; fin_cases j; simp [C, d, xStar, Matrix.toEuclideanLin]; norm_num
    have hr : reluVec (ξStar + (1 : ℝ) • (C.toEuclideanLin xStar - d)) = ξStar := by
      rw [hCx, smul_zero, add_zero]; ext j; fin_cases j; simp [reluVec_apply, ξStar]
    rw [affineIneqSPPIField_ineqPack, hgx, hr]; ext (i | j)
    · fin_cases i <;> simp [C, ξStar, Matrix.toEuclideanLin]
    · fin_cases j; simp [ξStar]
  have hkkt := (affineIneqSPPIField_eq_zero_iff_isKKT f C d one_pos one_pos xStar ξStar).mp heq0
  have hql := quLiAugPDGDField_eq_affineIneqSPPIField f C d one_pos 1 (ineqPack xStar ξStar)
  rw [one_mul] at hql
  have hprox := proxAugPDGDField_eq_affineIneqSPPIField f C d one_pos (ineqPack xStar ξStar)
  rw [div_one] at hprox
  have hε_mem : (1 / 4 : ℝ) ∈ Set.Ioo 0 (1 / Real.sqrt 2) := ⟨by norm_num,
    (lt_div_iff₀ (by positivity)).mpr <| by
      have hsq : ((1 / 4 : ℝ) * Real.sqrt 2) ^ 2 < 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
      nlinarith [show 0 ≤ (1 / 4 : ℝ) * Real.sqrt 2 by positivity]⟩
  obtain ⟨cStar, αStar, κStar, hfeas, hcStar, _, _, hPpal, _⟩ :=
    contractivity_pal hass d one_pos hε_mem
  exact ⟨hass, hcIn, hP, heq0, hkkt, hql, hprox, cStar, αStar, κStar, hfeas, hcStar, hPpal⟩

end ConcreteWitness

end

end Papers.arxiv_2609_31086
