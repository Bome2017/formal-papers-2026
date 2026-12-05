module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haripada Sau, "On de Branges--Rovnyak
   Kernels Admitting a Complete Pick Factor", arXiv:2606.09680,
   https://arxiv.org/abs/2606.09680. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_09680/README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Papers.arxiv_2606_09680.Kernels
public import Papers.arxiv_2606_09680.LurkingIsometry

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.CircleAverage

/-!
# Operator Realization Formulas and Operator-Valued Schur--Pick Positivity

This module proves the 1-variable and bidisk transfer-function realization formulas (holomorphicity,
contractivity, and interpolation from block operator equations) together with positive
semi-definiteness of the operator-valued Schur--Pick kernel associated to a contractive holomorphic
operator-valued function on the open unit disk.

## Main declarations

- `realization1D`, `differentiableOn_realization1D`, `norm_realization1D_le_one`,
  `realization1D_eval_of_blockOp`: 1-variable operator realization
  `A + z • (B ∘L (1 - z • D)⁻¹ ∘L C)`.
- `hybridBidiskRealization`, `differentiableOn_hybridBidiskRealization`,
  `norm_hybridBidiskRealization_le_one`: hybrid bidisk realization
  `A(z₂) + z₁ B(z₂) (1 - z₁ D(z₂))⁻¹ C(z₂)`.
- `bidiskRealization`, `differentiableOn_bidiskRealization`, `norm_bidiskRealization_le_one`:
  2-variable Agler bidisk realization `A + B diag(z₁, z₂) (1 - D diag(z₁, z₂))⁻¹ C`.
- `isPosSemidefKernel_schurPick`: positive semi-definiteness of
  `(x, y) ↦ (⟪ξ y, ξ x⟫_ℂ - ⟪Θ (φ y) (ξ y), Θ (φ x) (ξ x)⟫_ℂ) / (1 - φ x * conj (φ y))`
  for contractive holomorphic `Θ : ℂ → (E₁ →L[ℂ] E₂)` on `Metric.ball 0 1`.

## Source correspondence

In `deBR.tex` (`arXiv:2606.09680v1`):

- Section 2 (`\label{Realization}` and proof of `(2) ⇒ (1)`): `realization1D`,
  `differentiableOn_realization1D`, `norm_realization1D_le_one`, `isPosSemidefKernel_schurPick`.
- Section 3.1:
  `hybridBidiskRealization`, `bidiskRealization`.
- Section 3.2 (Example 3.5 realization of `Φ`): `realization1D`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter Metric Set
open scoped ComplexOrder InnerProductSpace Matrix Topology

namespace Papers.arxiv_2606_09680

/-! ### One-variable operator realization formula -/

section Realization1D

variable {E₁ E₂ U : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  [NormedAddCommGroup U] [NormedSpace ℂ U]

/-- One-variable transfer-function realization `Ψ(z) = A + z B (1 - z D)⁻¹ C`. -/
noncomputable def realization1D
    (A : E₁ →L[ℂ] E₂) (B : U →L[ℂ] E₂) (C : E₁ →L[ℂ] U) (D : U →L[ℂ] U) (z : ℂ) :
    E₁ →L[ℂ] E₂ :=
  A + z • (B ∘L Ring.inverse (1 - z • D) ∘L C)

lemma realization1D_def
    (A : E₁ →L[ℂ] E₂) (B : U →L[ℂ] E₂) (C : E₁ →L[ℂ] U) (D : U →L[ℂ] U) (z : ℂ) :
    realization1D A B C D z = A + z • (B ∘L Ring.inverse (1 - z • D) ∘L C) := by rfl

@[simp, grind =]
lemma realization1D_apply
    (A : E₁ →L[ℂ] E₂) (B : U →L[ℂ] E₂) (C : E₁ →L[ℂ] U) (D : U →L[ℂ] U) (z : ℂ) (e : E₁) :
    realization1D A B C D z e = A e + z • B (Ring.inverse (1 - z • D) (C e)) := by rfl

/-- When `[CompleteSpace U]` and `‖D‖ ≤ 1`, `realization1D A B C D` is holomorphic on the open unit
disk `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_realization1D [CompleteSpace U]
    (A : E₁ →L[ℂ] E₂) (B : U →L[ℂ] E₂) (C : E₁ →L[ℂ] U) {D : U →L[ℂ] U} (hD : ‖D‖ ≤ 1) :
    DifferentiableOn ℂ (realization1D A B C D) (ball (0 : ℂ) 1) := by
  intro z hz
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hzD : ‖z • D‖ < 1 := by
    calc ‖z • D‖ = ‖z‖ * ‖D‖ := norm_smul z D
      _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hD (norm_nonneg z)
      _ < 1 := by linarith
  have hunit : IsUnit ((1 : U →L[ℂ] U) - z • D) := isUnit_one_sub_of_norm_lt_one hzD
  have h1 : DifferentiableWithinAt ℂ (fun w : ℂ ↦ (1 : U →L[ℂ] U) - w • D) (ball 0 1) z := by
    fun_prop
  have hinv : DifferentiableWithinAt ℂ (fun w : ℂ ↦ Ring.inverse ((1 : U →L[ℂ] U) - w • D))
      (ball 0 1) z :=
    h1.inverse hunit
  let L₁ : (U →L[ℂ] U) →L[ℂ] (U →L[ℂ] E₂) := ContinuousLinearMap.compL ℂ U U E₂ B
  let L₂ : (U →L[ℂ] E₂) →L[ℂ] (E₁ →L[ℂ] E₂) := (ContinuousLinearMap.compL ℂ E₁ U E₂).flip C
  have hcomp1 : DifferentiableWithinAt ℂ
      (fun w : ℂ ↦ B ∘L Ring.inverse ((1 : U →L[ℂ] U) - w • D)) (ball 0 1) z :=
    L₁.differentiableAt.comp_differentiableWithinAt z hinv
  have hcomp : DifferentiableWithinAt ℂ
      (fun w : ℂ ↦ (B ∘L Ring.inverse ((1 : U →L[ℂ] U) - w • D)) ∘L C) (ball 0 1) z :=
    L₂.differentiableAt.comp_differentiableWithinAt z hcomp1
  have hsmul : DifferentiableWithinAt ℂ
      (fun w : ℂ ↦ w • (B ∘L Ring.inverse ((1 : U →L[ℂ] U) - w • D) ∘L C)) (ball 0 1) z :=
    differentiableWithinAt_id.smul hcomp
  exact (differentiableWithinAt_const A).add hsmul

/-- When `[CompleteSpace U]` and `blockOp A B C D` is a contraction on `WithLp 2`, `realization1D`
is contractive (`‖realization1D A B C D z‖ ≤ 1`) at every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_realization1D_le_one [CompleteSpace U]
    {A : E₁ →L[ℂ] E₂} {B : U →L[ℂ] E₂} {C : E₁ →L[ℂ] U} {D : U →L[ℂ] U}
    (hV : ‖blockOp A B C D‖ ≤ 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖realization1D A B C D z‖ ≤ 1 := by
  have hD : ‖D‖ ≤ 1 := norm_block22_le_one hV
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hzD : ‖z • D‖ < 1 := by
    calc ‖z • D‖ = ‖z‖ * ‖D‖ := norm_smul z D
      _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hD (norm_nonneg z)
      _ < 1 := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun e ↦ ?_
  let ξ : U := Ring.inverse (1 - z • D) (C e)
  have hξ : C e + D (z • ξ) = ξ := by
    simpa [map_smul] using (eq_inverse_one_sub_iff hzD).mpr rfl
  have hpsi : A e + B (z • ξ) = realization1D A B C D z e := by
    simp [ξ, map_smul]
  have hblk : blockOp A B C D (WithLp.toLp 2 (e, z • ξ)) =
      WithLp.toLp 2 (realization1D A B C D z e, ξ) := by
    rw [blockOp_apply, hpsi, hξ]
  have hle1 : ‖blockOp A B C D (WithLp.toLp 2 (e, z • ξ))‖ ≤ ‖WithLp.toLp 2 (e, z • ξ)‖ := by
    calc ‖blockOp A B C D (WithLp.toLp 2 (e, z • ξ))‖
        ≤ ‖blockOp A B C D‖ * ‖WithLp.toLp 2 (e, z • ξ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖WithLp.toLp 2 (e, z • ξ)‖ := mul_le_mul_of_nonneg_right hV (norm_nonneg _)
      _ = ‖WithLp.toLp 2 (e, z • ξ)‖ := one_mul _
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle1 2
  rw [hblk] at hsq
  have hlhs : ‖WithLp.toLp 2 (realization1D A B C D z e, ξ)‖ ^ 2 =
      ‖realization1D A B C D z e‖ ^ 2 + ‖ξ‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  have hrhs : ‖WithLp.toLp 2 (e, z • ξ)‖ ^ 2 = ‖e‖ ^ 2 + ‖z • ξ‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  rw [hlhs, hrhs, norm_smul, mul_pow] at hsq
  have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  have hsub : ‖realization1D A B C D z e‖ ^ 2 ≤ (1 * ‖e‖) ^ 2 := by
    nlinarith [sq_nonneg ‖ξ‖]
  nlinarith [norm_nonneg (realization1D A B C D z e), norm_nonneg e]

/-- Eliminating the hidden state `u` from `blockOp A B C D (e₁, z • u) = (e₂, u)` yields
`u = (1 - z • D)⁻¹ (C e₁)` and `realization1D A B C D z e₁ = e₂`. -/
theorem realization1D_eval_of_blockOp [CompleteSpace U]
    {A : E₁ →L[ℂ] E₂} {B : U →L[ℂ] E₂} {C : E₁ →L[ℂ] U} {D : U →L[ℂ] U}
    (hD : ‖D‖ ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) {e₁ : E₁} {e₂ : E₂} {u : U}
    (hblk : blockOp A B C D (WithLp.toLp 2 (e₁, z • u)) = WithLp.toLp 2 (e₂, u)) :
    u = Ring.inverse (1 - z • D) (C e₁) ∧ realization1D A B C D z e₁ = e₂ := by
  have hzD : ‖z • D‖ < 1 := by
    calc ‖z • D‖ = ‖z‖ * ‖D‖ := norm_smul z D
      _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hD (norm_nonneg z)
      _ < 1 := by linarith
  rw [blockOp_apply] at hblk
  have hfst : A e₁ + B (z • u) = e₂ := congr_arg WithLp.fst hblk
  have hsnd : C e₁ + (z • D) u = u := by
    simpa [map_smul] using congr_arg WithLp.snd hblk
  have hu : u = Ring.inverse (1 - z • D) (C e₁) := (eq_inverse_one_sub_iff hzD).mp hsnd
  refine ⟨hu, ?_⟩
  rw [realization1D_apply, ← hu, ← map_smul, hfst]

end Realization1D

/-! ### Bidisk realization formulas -/

section BidiskRealization

/-- Hybrid bidisk realization `Φ(z₁, z₂) = A(z₂) + z₁ B(z₂) (1 - z₁ D(z₂))⁻¹ C(z₂)` built from a
holomorphic operator-valued family on `Metric.ball 0 1`. -/
noncomputable def hybridBidiskRealization {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : ℂ → ℂ) (B : ℂ → (X →L[ℂ] ℂ)) (C : ℂ → X) (D : ℂ → (X →L[ℂ] X)) (p : ℂ × ℂ) : ℂ :=
  A p.2 + p.1 * B p.2 (Ring.inverse (1 - p.1 • D p.2) (C p.2))

lemma hybridBidiskRealization_def {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : ℂ → ℂ) (B : ℂ → (X →L[ℂ] ℂ)) (C : ℂ → X) (D : ℂ → (X →L[ℂ] X)) (p : ℂ × ℂ) :
    hybridBidiskRealization A B C D p =
      A p.2 + p.1 * B p.2 (Ring.inverse (1 - p.1 • D p.2) (C p.2)) := by rfl

@[simp, grind =]
lemma hybridBidiskRealization_apply {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : ℂ → ℂ) (B : ℂ → (X →L[ℂ] ℂ)) (C : ℂ → X) (D : ℂ → (X →L[ℂ] X)) (z₁ z₂ : ℂ) :
    hybridBidiskRealization A B C D (z₁, z₂) =
      A z₂ + z₁ * B z₂ (Ring.inverse (1 - z₁ • D z₂) (C z₂)) := by rfl

/-- When `[CompleteSpace X]`, `A, B, C, D` are holomorphic on `Metric.ball (0 : ℂ) 1`, and
`‖D z‖ ≤ 1` on `Metric.ball (0 : ℂ) 1`, `hybridBidiskRealization A B C D` is holomorphic on the
open bidisk `Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_hybridBidiskRealization {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {A : ℂ → ℂ} {B : ℂ → (X →L[ℂ] ℂ)} {C : ℂ → X} {D : ℂ → (X →L[ℂ] X)}
    (hA : DifferentiableOn ℂ A (ball 0 1)) (hB : DifferentiableOn ℂ B (ball 0 1))
    (hC : DifferentiableOn ℂ C (ball 0 1)) (hD : DifferentiableOn ℂ D (ball 0 1))
    (hD_norm : ∀ z ∈ ball (0 : ℂ) 1, ‖D z‖ ≤ 1) :
    DifferentiableOn ℂ (hybridBidiskRealization A B C D) (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) := by
  intro p hp
  have hp1 : p.1 ∈ ball (0 : ℂ) 1 := hp.1
  have hp2 : p.2 ∈ ball (0 : ℂ) 1 := hp.2
  have hp1_lt : ‖p.1‖ < 1 := mem_ball_zero_iff.mp hp1
  have hzD : ‖p.1 • D p.2‖ < 1 := by
    calc ‖p.1 • D p.2‖ = ‖p.1‖ * ‖D p.2‖ := norm_smul p.1 (D p.2)
      _ ≤ ‖p.1‖ * 1 := mul_le_mul_of_nonneg_left (hD_norm p.2 hp2) (norm_nonneg p.1)
      _ < 1 := by linarith
  have hunit : IsUnit ((1 : X →L[ℂ] X) - p.1 • D p.2) := isUnit_one_sub_of_norm_lt_one hzD
  let Ω := ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1
  have hMaps2 : MapsTo Prod.snd Ω (ball (0 : ℂ) 1) := fun _ hq ↦ hq.2
  have hfst : DifferentiableWithinAt ℂ Prod.fst Ω p := (differentiable_fst p).differentiableWithinAt
  have hsnd : DifferentiableWithinAt ℂ Prod.snd Ω p := (differentiable_snd p).differentiableWithinAt
  have hdA : DifferentiableWithinAt ℂ (fun q : ℂ × ℂ ↦ A q.2) Ω p :=
    (hA p.2 hp2).comp p hsnd hMaps2
  have hdB : DifferentiableWithinAt ℂ (fun q : ℂ × ℂ ↦ B q.2) Ω p :=
    (hB p.2 hp2).comp p hsnd hMaps2
  have hdC : DifferentiableWithinAt ℂ (fun q : ℂ × ℂ ↦ C q.2) Ω p :=
    (hC p.2 hp2).comp p hsnd hMaps2
  have hdD : DifferentiableWithinAt ℂ (fun q : ℂ × ℂ ↦ D q.2) Ω p :=
    (hD p.2 hp2).comp p hsnd hMaps2
  have h1sub : DifferentiableWithinAt ℂ
      (fun q : ℂ × ℂ ↦ (1 : X →L[ℂ] X) - q.1 • D q.2) Ω p :=
    (differentiableWithinAt_const 1).sub (hfst.smul hdD)
  have hinv : DifferentiableWithinAt ℂ
      (fun q : ℂ × ℂ ↦ Ring.inverse ((1 : X →L[ℂ] X) - q.1 • D q.2)) Ω p :=
    h1sub.inverse hunit
  have happ1 : DifferentiableWithinAt ℂ
      (fun q : ℂ × ℂ ↦ Ring.inverse ((1 : X →L[ℂ] X) - q.1 • D q.2) (C q.2)) Ω p := by
    let bil := isBoundedBilinearMap_apply (𝕜 := ℂ) (E := X) (F := X)
    exact (bil.differentiableAt _).comp_differentiableWithinAt p (hinv.prodMk hdC)
  have happ2 : DifferentiableWithinAt ℂ
      (fun q : ℂ × ℂ ↦ B q.2 (Ring.inverse ((1 : X →L[ℂ] X) - q.1 • D q.2) (C q.2))) Ω p := by
    let bil := isBoundedBilinearMap_apply (𝕜 := ℂ) (E := X) (F := ℂ)
    exact (bil.differentiableAt _).comp_differentiableWithinAt p (hdB.prodMk happ1)
  exact hdA.add (hfst.mul happ2)

/-- When `[CompleteSpace X]` and the block operator family `(A(z), B(z); C(z), D(z))` is
contractive for every `z ∈ Metric.ball (0 : ℂ) 1`, `hybridBidiskRealization A B C D` is bounded by
`1` in norm on the open bidisk. -/
theorem norm_hybridBidiskRealization_le_one {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {A : ℂ → ℂ} {B : ℂ → (X →L[ℂ] ℂ)} {C : ℂ → X} {D : ℂ → (X →L[ℂ] X)}
    (hV : ∀ z ∈ ball (0 : ℂ) 1,
      ‖blockOp (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (A z)) (B z)
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (C z)) (D z)‖ ≤ 1)
    {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) :
    ‖hybridBidiskRealization A B C D p‖ ≤ 1 := by
  have h1d := norm_realization1D_le_one (hV p.2 hp.2) hp.1
  have heq : hybridBidiskRealization A B C D p =
      realization1D (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (A p.2)) (B p.2)
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (C p.2)) (D p.2) p.1 1 := by
    simp [hybridBidiskRealization_def]
  rw [heq]
  simpa using (ContinuousLinearMap.le_opNorm _ (1 : ℂ)).trans
    (mul_le_of_le_one_left (by positivity) h1d)

/-- Two-variable Agler bidisk realization
`Ψ(z₁, z₂) = A + B diag(z₁, z₂) (1 - D diag(z₁, z₂))⁻¹ C`. -/
noncomputable def bidiskRealization {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (A : ℂ) (B : WithLp 2 (X₁ × X₂) →L[ℂ] ℂ) (C : WithLp 2 (X₁ × X₂))
    (D : WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂)) (p : ℂ × ℂ) : ℂ :=
  A + B (diagOp p.1 p.2 (Ring.inverse (1 - D ∘L diagOp p.1 p.2) C))

lemma bidiskRealization_def {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (A : ℂ) (B : WithLp 2 (X₁ × X₂) →L[ℂ] ℂ) (C : WithLp 2 (X₁ × X₂))
    (D : WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂)) (p : ℂ × ℂ) :
    bidiskRealization A B C D p =
      A + B (diagOp p.1 p.2 (Ring.inverse (1 - D ∘L diagOp p.1 p.2) C)) := by rfl

@[simp, grind =]
lemma bidiskRealization_apply {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (A : ℂ) (B : WithLp 2 (X₁ × X₂) →L[ℂ] ℂ) (C : WithLp 2 (X₁ × X₂))
    (D : WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂)) (z₁ z₂ : ℂ) :
    bidiskRealization A B C D (z₁, z₂) =
      A + B (diagOp z₁ z₂ (Ring.inverse (1 - D ∘L diagOp z₁ z₂) C)) := by rfl

/-- When `[CompleteSpace X₁]`, `[CompleteSpace X₂]`, and `‖D‖ ≤ 1`,
`bidiskRealization A B C D` is holomorphic on `Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_bidiskRealization {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [CompleteSpace X₂]
    (A : ℂ) (B : WithLp 2 (X₁ × X₂) →L[ℂ] ℂ) (C : WithLp 2 (X₁ × X₂))
    {D : WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂)} (hD : ‖D‖ ≤ 1) :
    DifferentiableOn ℂ (bidiskRealization A B C D) (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) := by
  let W := WithLp 2 (X₁ × X₂)
  let P₁ : W →L[ℂ] W := blockOp (ContinuousLinearMap.id ℂ X₁) 0 0 0
  let P₂ : W →L[ℂ] W := blockOp 0 0 0 (ContinuousLinearMap.id ℂ X₂)
  have hdiag : ∀ z₁ z₂ : ℂ, diagOp (X₁ := X₁) (X₂ := X₂) z₁ z₂ = z₁ • P₁ + z₂ • P₂ := by
    intro z₁ z₂
    ext x
    have hx : x = WithLp.toLp 2 (x.fst, x.snd) := rfl
    rw [hx]
    apply (WithLp.equiv 2 _).injective
    ext <;> simp [P₁, P₂]
  let Ω := ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1
  intro p hp
  have hp_max : max ‖p.1‖ ‖p.2‖ < 1 :=
    max_lt (mem_ball_zero_iff.mp hp.1) (mem_ball_zero_iff.mp hp.2)
  have hnorm_lt : ‖D ∘L diagOp p.1 p.2‖ < 1 := by
    calc ‖D ∘L diagOp p.1 p.2‖ ≤ ‖D‖ * ‖diagOp (X₁ := X₁) (X₂ := X₂) p.1 p.2‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * max ‖p.1‖ ‖p.2‖ :=
          mul_le_mul hD (norm_diagOp_le p.1 p.2) (norm_nonneg _) zero_le_one
      _ < 1 := by linarith
  have hunit : IsUnit ((1 : W →L[ℂ] W) - D ∘L diagOp p.1 p.2) :=
    isUnit_one_sub_of_norm_lt_one hnorm_lt
  have hfst : DifferentiableWithinAt ℂ Prod.fst Ω p := (differentiable_fst p).differentiableWithinAt
  have hsnd : DifferentiableWithinAt ℂ Prod.snd Ω p := (differentiable_snd p).differentiableWithinAt
  have hddiag : DifferentiableWithinAt ℂ (fun q : ℂ × ℂ ↦ diagOp (X₁ := X₁) (X₂ := X₂) q.1 q.2)
      Ω p := by
    simp_rw [hdiag]
    exact (hfst.smul_const P₁).add (hsnd.smul_const P₂)
  have hdcomp : DifferentiableWithinAt ℂ
      (fun q : ℂ × ℂ ↦ (1 : W →L[ℂ] W) - D ∘L diagOp q.1 q.2) Ω p :=
    (differentiableWithinAt_const 1).sub
      ((ContinuousLinearMap.compL ℂ W W W D).differentiableAt.comp_differentiableWithinAt p
        hddiag)
  have hdinv : DifferentiableWithinAt ℂ
      (fun q : ℂ × ℂ ↦ Ring.inverse ((1 : W →L[ℂ] W) - D ∘L diagOp q.1 q.2)) Ω p :=
    hdcomp.inverse hunit
  have hdappC : DifferentiableWithinAt ℂ
      (fun q : ℂ × ℂ ↦ Ring.inverse ((1 : W →L[ℂ] W) - D ∘L diagOp q.1 q.2) C) Ω p :=
    (ContinuousLinearMap.apply ℂ W C).differentiableAt.comp_differentiableWithinAt p hdinv
  have hdappDiag : DifferentiableWithinAt ℂ
      (fun q : ℂ × ℂ ↦ diagOp q.1 q.2 (Ring.inverse ((1 : W →L[ℂ] W) - D ∘L diagOp q.1 q.2) C))
      Ω p := by
    let bil := isBoundedBilinearMap_apply (𝕜 := ℂ) (E := W) (F := W)
    exact (bil.differentiableAt _).comp_differentiableWithinAt p (hddiag.prodMk hdappC)
  exact (differentiableWithinAt_const A).add
    (B.differentiableAt.comp_differentiableWithinAt p hdappDiag)

/-- When `[CompleteSpace X₁]`, `[CompleteSpace X₂]`, and the block operator `(A, B; C, D)` is a
contraction, `bidiskRealization A B C D` is bounded by `1` in norm on the open bidisk. -/
theorem norm_bidiskRealization_le_one {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [CompleteSpace X₂]
    {A : ℂ} {B : WithLp 2 (X₁ × X₂) →L[ℂ] ℂ} {C : WithLp 2 (X₁ × X₂)}
    {D : WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂)}
    (hV : ‖blockOp (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) A) B
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) C) D‖ ≤ 1)
    {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) :
    ‖bidiskRealization A B C D p‖ ≤ 1 := by
  have hD : ‖D‖ ≤ 1 := norm_block22_le_one hV
  have hp_max : max ‖p.1‖ ‖p.2‖ < 1 :=
    max_lt (mem_ball_zero_iff.mp hp.1) (mem_ball_zero_iff.mp hp.2)
  have hnorm_lt : ‖D ∘L diagOp p.1 p.2‖ < 1 := by
    calc ‖D ∘L diagOp p.1 p.2‖ ≤ ‖D‖ * ‖diagOp (X₁ := X₁) (X₂ := X₂) p.1 p.2‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * max ‖p.1‖ ‖p.2‖ :=
          mul_le_mul hD (norm_diagOp_le p.1 p.2) (norm_nonneg _) zero_le_one
      _ < 1 := by linarith
  let w : WithLp 2 (X₁ × X₂) := Ring.inverse (1 - D ∘L diagOp p.1 p.2) C
  let y : WithLp 2 (X₁ × X₂) := diagOp p.1 p.2 w
  have hw : C + D y = w := (eq_inverse_one_sub_iff hnorm_lt).mpr rfl
  let V := blockOp (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) A) B
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) C) D
  have hblk : V (WithLp.toLp 2 (1, y)) = WithLp.toLp 2 (bidiskRealization A B C D p, w) := by
    apply (WithLp.equiv 2 _).injective
    ext
    · simp [V, y, w, bidiskRealization_def]
    · simpa [V] using hw
  have hle1 : ‖V (WithLp.toLp 2 (1, y))‖ ≤ ‖WithLp.toLp 2 ((1 : ℂ), y)‖ := by
    calc ‖V (WithLp.toLp 2 (1, y))‖ ≤ ‖V‖ * ‖WithLp.toLp 2 ((1 : ℂ), y)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖WithLp.toLp 2 ((1 : ℂ), y)‖ := mul_le_mul_of_nonneg_right hV (norm_nonneg _)
      _ = ‖WithLp.toLp 2 ((1 : ℂ), y)‖ := one_mul _
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle1 2
  rw [hblk] at hsq
  have hlhs : ‖WithLp.toLp 2 (bidiskRealization A B C D p, w)‖ ^ 2 =
      ‖bidiskRealization A B C D p‖ ^ 2 + ‖w‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  have hrhs : ‖WithLp.toLp 2 ((1 : ℂ), y)‖ ^ 2 = ‖(1 : ℂ)‖ ^ 2 + ‖y‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  rw [hlhs, hrhs, norm_one, one_pow] at hsq
  have hy_le : ‖y‖ ≤ ‖w‖ := by
    calc ‖y‖ ≤ ‖diagOp (X₁ := X₁) (X₂ := X₂) p.1 p.2‖ * ‖w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ max ‖p.1‖ ‖p.2‖ * ‖w‖ :=
          mul_le_mul_of_nonneg_right (norm_diagOp_le p.1 p.2) (norm_nonneg w)
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hp_max.le (norm_nonneg w)
      _ = ‖w‖ := one_mul _
  have hy_sq : ‖y‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy_le 2
  nlinarith [norm_nonneg (bidiskRealization A B C D p)]

end BidiskRealization

/-! ### Operator-valued Schur--Pick positivity on the open unit disk -/

section SchurPick

private lemma circleAverage_conj {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hf : CircleIntegrable f c R) :
    Real.circleAverage (fun z ↦ starRingEnd ℂ (f z)) c R =
      starRingEnd ℂ (Real.circleAverage f c R) :=
  (Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ).circleAverage_comp_comm hf

private lemma one_sub_mul_ne_zero_of_closedBall {w ζ : ℂ} (hw : ‖w‖ < 1)
    (hζ : ζ ∈ closedBall (0 : ℂ) 1) : 1 - ζ * w ≠ 0 := by
  intro h0
  have heq : ζ * w = 1 := (sub_eq_zero.mp h0).symm
  have hζ_le : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp hζ
  have hlt : ‖ζ * w‖ < 1 := by
    calc ‖ζ * w‖ = ‖ζ‖ * ‖w‖ := norm_mul ζ w
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hζ_le (norm_nonneg w)
      _ < 1 := by linarith
  rw [heq, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma circleAverage_cauchy_bilinear {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    Real.circleAverage
        (fun ζ ↦ (1 - ζ * starRingEnd ℂ b)⁻¹ * (1 - starRingEnd ℂ ζ * a)⁻¹) 0 1 =
      (1 - a * starRingEnd ℂ b)⁻¹ := by
  let f₁ : ℂ → ℂ := fun ζ ↦ (1 - ζ * starRingEnd ℂ b)⁻¹
  let f₂ : ℂ → ℂ := fun ζ ↦ ζ * starRingEnd ℂ a * (1 - ζ * starRingEnd ℂ a)⁻¹
  have hf₁_diff : DifferentiableOn ℂ f₁ (closedBall (0 : ℂ) 1) := by
    intro ζ hζ
    have hne : 1 - ζ * starRingEnd ℂ b ≠ 0 :=
      one_sub_mul_ne_zero_of_closedBall (by simpa using hb) hζ
    exact ((differentiableWithinAt_const 1).sub
      (differentiableWithinAt_id.mul_const _)).inv hne
  have hf₂_diff : DifferentiableOn ℂ f₂ (closedBall (0 : ℂ) 1) := by
    intro ζ hζ
    have hne : 1 - ζ * starRingEnd ℂ a ≠ 0 :=
      one_sub_mul_ne_zero_of_closedBall (by simpa using ha) hζ
    exact (differentiableWithinAt_id.mul_const _).mul
      (((differentiableWithinAt_const 1).sub (differentiableWithinAt_id.mul_const _)).inv hne)
  have hf₁_avg : Real.circleAverage f₁ 0 1 = 1 := by
    have hcl : DiffContOnCl ℂ f₁ (ball (0 : ℂ) |(1 : ℝ)|) := by
      rw [abs_one]
      exact (hf₁_diff.mono closure_ball_subset_closedBall).diffContOnCl
    simpa [f₁] using hcl.circleAverage
  have hf₂_avg : Real.circleAverage f₂ 0 1 = 0 := by
    have hcl : DiffContOnCl ℂ f₂ (ball (0 : ℂ) |(1 : ℝ)|) := by
      rw [abs_one]
      exact (hf₂_diff.mono closure_ball_subset_closedBall).diffContOnCl
    simpa [f₂] using hcl.circleAverage
  have hci₁ : CircleIntegrable f₁ 0 1 := by
    refine ContinuousOn.circleIntegrable' ?_
    rw [abs_one]
    exact hf₁_diff.continuousOn.mono sphere_subset_closedBall
  have hci₂_raw : CircleIntegrable f₂ 0 1 := by
    refine ContinuousOn.circleIntegrable' ?_
    rw [abs_one]
    exact hf₂_diff.continuousOn.mono sphere_subset_closedBall
  have hci₂ : CircleIntegrable (fun ζ ↦ starRingEnd ℂ (f₂ ζ)) 0 1 := by
    refine ContinuousOn.circleIntegrable' ?_
    rw [abs_one]
    exact Complex.continuous_conj.comp_continuousOn
      (hf₂_diff.continuousOn.mono sphere_subset_closedBall)
  have hab_ne : 1 - a * starRingEnd ℂ b ≠ 0 := by
    intro h0
    have heq : a * starRingEnd ℂ b = 1 := (sub_eq_zero.mp h0).symm
    have hlt : ‖a * starRingEnd ℂ b‖ < 1 := by
      calc ‖a * starRingEnd ℂ b‖ = ‖a‖ * ‖b‖ := by simp
        _ < 1 * 1 := mul_lt_mul'' ha hb (norm_nonneg _) (norm_nonneg _)
        _ = 1 := mul_one 1
    rw [heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hcongr : EqOn (fun ζ ↦ (1 - ζ * starRingEnd ℂ b)⁻¹ * (1 - starRingEnd ℂ ζ * a)⁻¹)
      (fun ζ ↦ (1 - a * starRingEnd ℂ b)⁻¹ * (f₁ ζ + starRingEnd ℂ (f₂ ζ)))
      (sphere (0 : ℂ) |(1 : ℝ)|) := by
    intro ζ hζ
    rw [abs_one, mem_sphere_zero_iff_norm] at hζ
    have hζ_cl : ζ ∈ closedBall (0 : ℂ) 1 := by simp [hζ]
    have h1 : 1 - ζ * starRingEnd ℂ b ≠ 0 :=
      one_sub_mul_ne_zero_of_closedBall (by simpa using hb) hζ_cl
    have h2 : 1 - starRingEnd ℂ ζ * a ≠ 0 := by
      intro h0
      apply one_sub_mul_ne_zero_of_closedBall (w := starRingEnd ℂ a) (by simpa using ha) hζ_cl
      simpa using congr_arg (starRingEnd ℂ) h0
    have hunit : ζ * starRingEnd ℂ ζ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
      norm_num
    have hsum : f₁ ζ + starRingEnd ℂ (f₂ ζ) =
        (1 - a * starRingEnd ℂ b) *
          ((1 - ζ * starRingEnd ℂ b)⁻¹ * (1 - starRingEnd ℂ ζ * a)⁻¹) := by
      dsimp [f₁, f₂]
      simp only [map_mul, map_inv₀, map_sub, map_one, starRingEnd_self_apply]
      simp only [← one_div]
      field_simp [h1, h2]
      linear_combination -a * starRingEnd ℂ b * hunit
    dsimp only
    rw [hsum, inv_mul_cancel_left₀ hab_ne]
  rw [Real.circleAverage_congr_sphere hcongr,
    show (fun ζ ↦ (1 - a * starRingEnd ℂ b)⁻¹ * (f₁ ζ + starRingEnd ℂ (f₂ ζ))) =
      fun ζ ↦ (1 - a * starRingEnd ℂ b)⁻¹ • (f₁ ζ + starRingEnd ℂ (f₂ ζ)) from rfl,
    Real.circleAverage_fun_smul, Real.circleAverage_fun_add hci₁ hci₂,
    circleAverage_conj hci₂_raw, hf₁_avg, hf₂_avg]
  simp

private lemma continuousOn_sum_univ {α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {n : ℕ} {s : Set α} {f : Fin n → α → E}
    (hf : ∀ i, ContinuousOn (f i) s) : ContinuousOn (fun x ↦ ∑ i, f i x) s := by
  classical
  have hgen : ∀ t : Finset (Fin n), ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | insert a t ha ih =>
      refine ((hf a).add ih).congr fun x _ ↦ ?_
      simp [Finset.sum_insert ha]
  exact hgen Finset.univ

private lemma differentiableOn_sum_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} {s : Set ℂ} {f : Fin n → ℂ → E}
    (hf : ∀ i, DifferentiableOn ℂ (f i) s) : DifferentiableOn ℂ (fun x ↦ ∑ i, f i x) s := by
  classical
  have hgen : ∀ t : Finset (Fin n), DifferentiableOn ℂ (fun x ↦ ∑ i ∈ t, f i x) s := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      have hadd := (hf a).add ih
      refine hadd.congr fun x _ ↦ ?_
      simp [Finset.sum_insert ha]
  exact hgen Finset.univ

private lemma circleAverage_inner_cauchySum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {n : ℕ} (d w : Fin n → ℂ) (hw : ∀ i, ‖w i‖ < 1) (v : Fin n → E) :
    let Φ : ℂ → E := fun ζ ↦ ∑ i, (d i * (1 - starRingEnd ℂ ζ * w i)⁻¹) • v i
    Real.circleAverage (fun ζ ↦ ⟪Φ ζ, Φ ζ⟫_ℂ) 0 1 =
      ∑ i, ∑ j, d i * starRingEnd ℂ (d j) * (1 - w i * starRingEnd ℂ (w j))⁻¹ * ⟪v j, v i⟫_ℂ := by
  intro Φ
  have hterm_ci : ∀ i j : Fin n, CircleIntegrable
      (fun ζ ↦ (d i * starRingEnd ℂ (d j) * ⟪v j, v i⟫_ℂ) •
        ((1 - ζ * starRingEnd ℂ (w j))⁻¹ * (1 - starRingEnd ℂ ζ * w i)⁻¹)) 0 1 := by
    intro i j
    refine ContinuousOn.circleIntegrable' ?_
    rw [abs_one]
    simp only [smul_eq_mul]
    refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
    · refine ContinuousOn.inv₀
        (continuousOn_const.sub (continuous_id.continuousOn.mul continuousOn_const))
        fun ζ hζ ↦ one_sub_mul_ne_zero_of_closedBall (by simpa using hw j)
          (sphere_subset_closedBall hζ)
    · refine ContinuousOn.inv₀
        (continuousOn_const.sub (Complex.continuous_conj.continuousOn.mul continuousOn_const))
        fun ζ hζ h0 ↦ ?_
      apply one_sub_mul_ne_zero_of_closedBall (w := starRingEnd ℂ (w i))
        (by simpa using hw i) (sphere_subset_closedBall hζ)
      simpa using congr_arg (starRingEnd ℂ) h0
  have hexp : (fun ζ ↦ ⟪Φ ζ, Φ ζ⟫_ℂ) = fun ζ ↦ ∑ i, ∑ j,
      (d i * starRingEnd ℂ (d j) * ⟪v j, v i⟫_ℂ) •
        ((1 - ζ * starRingEnd ℂ (w j))⁻¹ * (1 - starRingEnd ℂ ζ * w i)⁻¹) := by
    ext ζ
    dsimp only [Φ]
    rw [sum_inner]
    simp_rw [inner_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right]
    simp only [map_mul, map_inv₀, map_sub, map_one, starRingEnd_self_apply, smul_eq_mul]
    ring
  rw [hexp, Real.circleAverage_fun_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.circleAverage_fun_sum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.circleAverage_fun_smul, circleAverage_cauchy_bilinear (hw i) (hw j), smul_eq_mul]
      ring
    · exact fun j _ ↦ hterm_ci i j
  · intro i _
    have hsum := CircleIntegrable.sum Finset.univ fun j _ ↦ hterm_ci i j
    exact (circleIntegrable_congr fun ζ _ ↦ by simp).mp hsum

/-- **Operator-valued Schur--Pick positivity**: if `Θ : ℂ → (E₁ →L[ℂ] E₂)` is holomorphic and
contractive (`‖Θ z‖ ≤ 1`) on `Metric.ball (0 : ℂ) 1`, `φ : X → ℂ` maps into the open unit disk
(`‖φ x‖ < 1`), and `ξ : X → E₁`, then
`(x, y) ↦ (⟪ξ y, ξ x⟫_ℂ - ⟪Θ (φ y) (ξ y), Θ (φ x) (ξ x)⟫_ℂ) / (1 - φ x * conj (φ y))`
is positive semi-definite. -/
theorem isPosSemidefKernel_schurPick {X E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {Θ : ℂ → E₁ →L[ℂ] E₂} (hΘ_diff : DifferentiableOn ℂ Θ (ball (0 : ℂ) 1))
    (hΘ_norm : ∀ z ∈ ball (0 : ℂ) 1, ‖Θ z‖ ≤ 1)
    {φ : X → ℂ} (hφ : ∀ x : X, ‖φ x‖ < 1) (ξ : X → E₁) :
    IsPosSemidefKernel fun x y ↦
      (⟪ξ y, ξ x⟫_ℂ - ⟪Θ (φ y) (ξ y), Θ (φ x) (ξ x)⟫_ℂ) / (1 - φ x * starRingEnd ℂ (φ y)) := by
  rw [isPosSemidefKernel_iff]
  intro n x
  let z : Fin n → ℂ := fun i ↦ φ (x i)
  let e : Fin n → E₁ := fun i ↦ ξ (x i)
  have hz : ∀ i, ‖z i‖ < 1 := fun i ↦ hφ (x i)
  have hR₀_ex : ∃ R₀ : ℝ, 0 ≤ R₀ ∧ R₀ < 1 ∧ ∀ i : Fin n, ‖z i‖ ≤ R₀ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, le_rfl, zero_lt_one, fun i ↦ Fin.elim0 i⟩
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
      refine ⟨Finset.univ.sup' hne fun i ↦ ‖z i‖,
        le_trans (norm_nonneg _) (Finset.le_sup' (fun i ↦ ‖z i‖) (Finset.mem_univ ⟨0, hn⟩)),
        (Finset.sup'_lt_iff hne).mpr fun i _ ↦ hz i,
        fun i ↦ Finset.le_sup' (fun j ↦ ‖z j‖) (Finset.mem_univ i)⟩
  rcases hR₀_ex with ⟨R₀, hR₀_nonneg, hR₀_lt, hz_le_R₀⟩
  let rSeq : ℕ → ℝ := fun k ↦ 1 - (1 - R₀) / ((k : ℝ) + 2)
  have hr_gt : ∀ k : ℕ, R₀ < rSeq k := by
    intro k
    have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv : (1 - R₀) / ((k : ℝ) + 2) < 1 - R₀ := div_lt_self (by linarith) hk
    dsimp [rSeq]
    linarith
  have hr_pos : ∀ k : ℕ, 0 < rSeq k := fun k ↦ lt_of_le_of_lt hR₀_nonneg (hr_gt k)
  have hr_lt : ∀ k : ℕ, rSeq k < 1 := by
    intro k
    have hpos : 0 < (1 - R₀) / ((k : ℝ) + 2) := div_pos (by linarith) (by positivity)
    dsimp [rSeq]
    linarith
  have hr_tendsto : Tendsto rSeq atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 - R₀) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [rSeq] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  let M_dil : ℝ → Matrix (Fin n) (Fin n) ℂ := fun r ↦
    Matrix.of fun i j ↦
      (⟪e j, e i⟫_ℂ - ⟪Θ (z j) (e j), Θ (z i) (e i)⟫_ℂ) /
        (1 - (z i / (r : ℂ)) * starRingEnd ℂ (z j / (r : ℂ)))
  have hM_psd : ∀ k : ℕ, (M_dil (rSeq k)).PosSemidef := by
    intro k
    set r := rSeq k
    have hr0 : 0 < r := hr_pos k
    have hr1 : r < 1 := hr_lt k
    have hzr : ∀ i, ‖z i‖ < r := fun i ↦ lt_of_le_of_lt (hz_le_R₀ i) (hr_gt k)
    let w : Fin n → ℂ := fun i ↦ z i / (r : ℂ)
    have hw : ∀ i, ‖w i‖ < 1 := by
      intro i
      simp only [w, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact (div_lt_one hr0).mpr (hzr i)
    have hrw : ∀ i, (r : ℂ) * w i = z i := by
      intro i
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
      dsimp [w]
      field_simp [hr_ne]
    have hHerm : (M_dil r).IsHermitian := by
      ext i j
      simp only [M_dil, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, map_div₀,
        map_sub, map_one, map_mul, inner_conj_symm, starRingEnd_self_apply]
      congr 1
      ring
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun c ↦ ?_⟩
    let d : Fin n → ℂ := fun i ↦ starRingEnd ℂ (c i)
    let Θr : ℂ → E₁ →L[ℂ] E₂ := fun ζ ↦ Θ ((r : ℂ) * ζ)
    have h1r : 1 < 1 / r := one_lt_one_div hr0 hr1
    have hΘr_diff : DifferentiableOn ℂ Θr (ball (0 : ℂ) (1 / r)) := by
      intro ζ hζ
      have hmap : MapsTo (fun u : ℂ ↦ (r : ℂ) * u) (ball (0 : ℂ) (1 / r)) (ball (0 : ℂ) 1) := by
        intro u hu
        rw [mem_ball_zero_iff] at hu ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact (lt_div_iff₀' hr0).mp hu
      exact (hΘ_diff ((r : ℂ) * ζ) (hmap hζ)).comp ζ
        (differentiableWithinAt_id.const_mul _) hmap
    let H : Fin n → ℂ → E₂ := fun i ↦ dslope (fun ζ ↦ Θr ζ (e i)) (w i)
    have hH_diff : ∀ i : Fin n, DifferentiableOn ℂ (H i) (ball (0 : ℂ) (1 / r)) := by
      intro i
      have hwi : w i ∈ ball (0 : ℂ) (1 / r) :=
        mem_ball_zero_iff.mpr ((hw i).trans h1r)
      exact (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hwi)).mpr
        ((ContinuousLinearMap.apply ℂ E₂ (e i)).differentiable.comp_differentiableOn hΘr_diff)
    have hcl_sub : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) (1 / r) :=
      closedBall_subset_ball h1r
    let Φ₁ : ℂ → E₁ := fun ζ ↦ ∑ i, (d i * (1 - starRingEnd ℂ ζ * w i)⁻¹) • e i
    let Φ₂ : ℂ → E₂ := fun ζ ↦ Θr ζ (Φ₁ ζ)
    let A₂ : ℂ → E₂ := fun ζ ↦ ∑ i, (d i * (1 - starRingEnd ℂ ζ * w i)⁻¹) • Θ (z i) (e i)
    let B₂ : ℂ → E₂ := fun ζ ↦ ζ • ∑ i, d i • H i ζ
    have hsplit : ∀ ζ ∈ sphere (0 : ℂ) |(1 : ℝ)|, Φ₂ ζ = A₂ ζ + B₂ ζ := by
      intro ζ hζ
      rw [abs_one, mem_sphere_zero_iff_norm] at hζ
      have hζ_cl : ζ ∈ closedBall (0 : ℂ) 1 := by simp [hζ]
      have hunit : starRingEnd ℂ ζ * ζ = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
        norm_num
      simp only [Φ₂, Φ₁, A₂, B₂, map_sum, map_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne : 1 - starRingEnd ℂ ζ * w i ≠ 0 := by
        intro h0
        apply one_sub_mul_ne_zero_of_closedBall (w := starRingEnd ℂ (w i)) (by simpa using hw i)
          hζ_cl
        simpa using congr_arg (starRingEnd ℂ) h0
      have hrel : (1 - starRingEnd ℂ ζ * w i) * ζ = ζ - w i := by
        linear_combination -w i * hunit
      have hdsl : (ζ - w i) • H i ζ = Θr ζ (e i) - Θ (z i) (e i) := by
        have h1 := sub_smul_dslope (fun u ↦ Θr u (e i)) (w i) ζ
        simp [H, Θr, hrw i] at h1 ⊢
      have hvec : (1 - starRingEnd ℂ ζ * w i)⁻¹ • Θr ζ (e i) =
          (1 - starRingEnd ℂ ζ * w i)⁻¹ • Θ (z i) (e i) + ζ • H i ζ := by
        have hmul : (1 - starRingEnd ℂ ζ * w i) •
            ((1 - starRingEnd ℂ ζ * w i)⁻¹ • Θ (z i) (e i) + ζ • H i ζ) = Θr ζ (e i) := by
          rw [smul_add, smul_smul, mul_inv_cancel₀ hne, one_smul, smul_smul, hrel, hdsl,
            add_sub_cancel]
        rw [← hmul, smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [mul_smul, mul_smul, hvec, smul_add, smul_comm ζ (d i)]
    have horth : Real.circleAverage (fun ζ ↦ ⟪A₂ ζ, B₂ ζ⟫_ℂ) 0 1 = 0 := by
      let g : ℂ → ℂ := fun ζ ↦ ∑ j,
        starRingEnd ℂ (d j) * (1 - ζ * starRingEnd ℂ (w j))⁻¹ * ζ *
          innerSL ℂ (Θ (z j) (e j)) (∑ i, d i • H i ζ)
      have heq_g : (fun ζ ↦ ⟪A₂ ζ, B₂ ζ⟫_ℂ) = g := by
        ext ζ
        dsimp only [A₂, B₂, g]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_smul_left, inner_smul_right]
        simp only [map_mul, map_inv₀, map_sub, map_one, starRingEnd_self_apply,
          innerSL_apply_apply]
        ring
      have hg_diff : DifferentiableOn ℂ g (closedBall (0 : ℂ) 1) := by
        refine differentiableOn_sum_univ fun j ↦ ?_
        have hsumH : DifferentiableOn ℂ (fun ζ ↦ ∑ i, d i • H i ζ) (closedBall (0 : ℂ) 1) :=
          differentiableOn_sum_univ fun i ↦ ((hH_diff i).mono hcl_sub).const_smul (d i)
        have hinn : DifferentiableOn ℂ
            (fun ζ ↦ innerSL ℂ (Θ (z j) (e j)) (∑ i, d i • H i ζ)) (closedBall (0 : ℂ) 1) :=
          (innerSL ℂ (Θ (z j) (e j))).differentiable.comp_differentiableOn hsumH
        have hden : DifferentiableOn ℂ (fun ζ ↦ (1 - ζ * starRingEnd ℂ (w j))⁻¹)
            (closedBall (0 : ℂ) 1) := fun ζ hζ ↦
          (((differentiableWithinAt_const 1).sub
            (differentiableWithinAt_id.mul_const _)).inv
            (one_sub_mul_ne_zero_of_closedBall (by simpa using hw j) hζ))
        exact (((differentiableOn_const _).mul hden).mul differentiableOn_id).mul hinn
      have hg_cl : DiffContOnCl ℂ g (ball (0 : ℂ) |(1 : ℝ)|) := by
        rw [abs_one]
        exact (hg_diff.mono closure_ball_subset_closedBall).diffContOnCl
      rw [heq_g, hg_cl.circleAverage]
      simp [g]
    have hcont_A₂ : ContinuousOn A₂ (sphere (0 : ℂ) 1) := by
      refine continuousOn_sum_univ fun i ↦ ContinuousOn.smul ?_ continuousOn_const
      refine continuousOn_const.mul (ContinuousOn.inv₀
        (continuousOn_const.sub (Complex.continuous_conj.continuousOn.mul continuousOn_const))
        fun ζ hζ h0 ↦ ?_)
      apply one_sub_mul_ne_zero_of_closedBall (w := starRingEnd ℂ (w i))
        (by simpa using hw i) (sphere_subset_closedBall hζ)
      simpa using congr_arg (starRingEnd ℂ) h0
    have hcont_B₂ : ContinuousOn B₂ (sphere (0 : ℂ) 1) :=
      continuous_id.continuousOn.smul (continuousOn_sum_univ fun i ↦
        continuousOn_const.smul ((hH_diff i).continuousOn.mono
          (sphere_subset_closedBall.trans hcl_sub)))
    have hcont_Φ₁ : ContinuousOn Φ₁ (sphere (0 : ℂ) 1) := by
      refine continuousOn_sum_univ fun i ↦ ContinuousOn.smul ?_ continuousOn_const
      refine continuousOn_const.mul (ContinuousOn.inv₀
        (continuousOn_const.sub (Complex.continuous_conj.continuousOn.mul continuousOn_const))
        fun ζ hζ h0 ↦ ?_)
      apply one_sub_mul_ne_zero_of_closedBall (w := starRingEnd ℂ (w i))
        (by simpa using hw i) (sphere_subset_closedBall hζ)
      simpa using congr_arg (starRingEnd ℂ) h0
    have hci_A : CircleIntegrable (fun ζ ↦ ‖A₂ ζ‖ ^ 2) 0 1 := by
      refine ContinuousOn.circleIntegrable' ?_
      rw [abs_one]
      exact (continuous_norm.comp_continuousOn hcont_A₂).pow 2
    have hci_B : CircleIntegrable (fun ζ ↦ ‖B₂ ζ‖ ^ 2) 0 1 := by
      refine ContinuousOn.circleIntegrable' ?_
      rw [abs_one]
      exact (continuous_norm.comp_continuousOn hcont_B₂).pow 2
    have hci_AB_c : CircleIntegrable (fun ζ ↦ ⟪A₂ ζ, B₂ ζ⟫_ℂ) 0 1 := by
      refine ContinuousOn.circleIntegrable' ?_
      rw [abs_one]
      exact continuous_inner.comp_continuousOn (hcont_A₂.prodMk hcont_B₂)
    have hci_AB : CircleIntegrable (fun ζ ↦ 2 * (⟪A₂ ζ, B₂ ζ⟫_ℂ).re) 0 1 := by
      refine ContinuousOn.circleIntegrable' ?_
      rw [abs_one]
      exact continuousOn_const.mul
        (Complex.continuous_re.comp_continuousOn
          (continuous_inner.comp_continuousOn (hcont_A₂.prodMk hcont_B₂)))
    have hci_Φ₁_c : CircleIntegrable (fun ζ ↦ ⟪Φ₁ ζ, Φ₁ ζ⟫_ℂ) 0 1 := by
      refine ContinuousOn.circleIntegrable' ?_
      rw [abs_one]
      exact continuous_inner.comp_continuousOn (hcont_Φ₁.prodMk hcont_Φ₁)
    have hci_Φ₁ : CircleIntegrable (fun ζ ↦ ‖Φ₁ ζ‖ ^ 2) 0 1 := by
      refine ContinuousOn.circleIntegrable' ?_
      rw [abs_one]
      exact (continuous_norm.comp_continuousOn hcont_Φ₁).pow 2
    have hci_A_c : CircleIntegrable (fun ζ ↦ ⟪A₂ ζ, A₂ ζ⟫_ℂ) 0 1 := by
      refine ContinuousOn.circleIntegrable' ?_
      rw [abs_one]
      exact continuous_inner.comp_continuousOn (hcont_A₂.prodMk hcont_A₂)
    have horth_re : Real.circleAverage (fun ζ ↦ 2 * (⟪A₂ ζ, B₂ ζ⟫_ℂ).re) 0 1 = 0 := by
      have hre_avg :=
        (RCLike.reCLM (K := ℂ)).circleAverage_comp_comm hci_AB_c
      rw [show (fun ζ ↦ 2 * (⟪A₂ ζ, B₂ ζ⟫_ℂ).re) =
          fun ζ ↦ (2 : ℝ) • ((RCLike.reCLM (K := ℂ)) ∘ fun u ↦ ⟪A₂ u, B₂ u⟫_ℂ) ζ from rfl,
        Real.circleAverage_fun_smul, hre_avg, horth]
      simp
    have hpyth : ∀ ζ ∈ sphere (0 : ℂ) |(1 : ℝ)|,
        ‖A₂ ζ‖ ^ 2 + ‖B₂ ζ‖ ^ 2 + 2 * (⟪A₂ ζ, B₂ ζ⟫_ℂ).re ≤ ‖Φ₁ ζ‖ ^ 2 := by
      intro ζ hζ
      have hnorm_sum : ‖A₂ ζ + B₂ ζ‖ ^ 2 =
          ‖A₂ ζ‖ ^ 2 + ‖B₂ ζ‖ ^ 2 + 2 * (⟪A₂ ζ, B₂ ζ⟫_ℂ).re := by
        rw [norm_add_sq (𝕜 := ℂ)]
        simp only [RCLike.re_to_complex]
        ring
      rw [← hnorm_sum, ← hsplit ζ hζ]
      have hζ_norm : ‖ζ‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hζ
      have hrζ : (r : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hζ_norm,
          mul_one]
        exact hr1
      have hle : ‖Φ₂ ζ‖ ≤ ‖Φ₁ ζ‖ := by
        calc ‖Φ₂ ζ‖ ≤ ‖Θr ζ‖ * ‖Φ₁ ζ‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖Φ₁ ζ‖ := mul_le_mul_of_nonneg_right (hΘ_norm _ hrζ) (norm_nonneg _)
          _ = ‖Φ₁ ζ‖ := one_mul _
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have havg_le := Real.circleAverage_mono ((hci_A.add hci_B).add hci_AB) hci_Φ₁ hpyth
    rw [Real.circleAverage_add (hci_A.add hci_B) hci_AB,
      Real.circleAverage_add hci_A hci_B, horth_re, add_zero] at havg_le
    have hB_nonneg : 0 ≤ Real.circleAverage (fun ζ ↦ ‖B₂ ζ‖ ^ 2) 0 1 :=
      Real.circleAverage_nonneg_of_nonneg fun ζ _ ↦ sq_nonneg _
    have hA_le_Φ₁ : Real.circleAverage (fun ζ ↦ ‖A₂ ζ‖ ^ 2) 0 1 ≤
        Real.circleAverage (fun ζ ↦ ‖Φ₁ ζ‖ ^ 2) 0 1 := by linarith
    have hre_Φ₁ : Real.circleAverage (fun ζ ↦ ‖Φ₁ ζ‖ ^ 2) 0 1 =
        (Real.circleAverage (fun ζ ↦ ⟪Φ₁ ζ, Φ₁ ζ⟫_ℂ) 0 1).re := by
      have hfn : (fun ζ ↦ ‖Φ₁ ζ‖ ^ 2) =
          (RCLike.reCLM (K := ℂ)) ∘ fun ζ ↦ ⟪Φ₁ ζ, Φ₁ ζ⟫_ℂ := by
        ext ζ
        simp only [Function.comp_apply, RCLike.reCLM_apply, RCLike.re_to_complex]
        exact norm_sq_eq_re_inner (𝕜 := ℂ) (Φ₁ ζ)
      rw [hfn, (RCLike.reCLM (K := ℂ)).circleAverage_comp_comm hci_Φ₁_c]
      rfl
    have hre_A₂ : Real.circleAverage (fun ζ ↦ ‖A₂ ζ‖ ^ 2) 0 1 =
        (Real.circleAverage (fun ζ ↦ ⟪A₂ ζ, A₂ ζ⟫_ℂ) 0 1).re := by
      have hfn : (fun ζ ↦ ‖A₂ ζ‖ ^ 2) =
          (RCLike.reCLM (K := ℂ)) ∘ fun ζ ↦ ⟪A₂ ζ, A₂ ζ⟫_ℂ := by
        ext ζ
        simp only [Function.comp_apply, RCLike.reCLM_apply, RCLike.re_to_complex]
        exact norm_sq_eq_re_inner (𝕜 := ℂ) (A₂ ζ)
      rw [hfn, (RCLike.reCLM (K := ℂ)).circleAverage_comp_comm hci_A_c]
      rfl
    rw [hre_A₂, hre_Φ₁, circleAverage_inner_cauchySum d w hw,
      circleAverage_inner_cauchySum d w hw] at hA_le_Φ₁
    have hquad_eq : star c ⬝ᵥ M_dil r *ᵥ c =
        (∑ i, ∑ j, d i * starRingEnd ℂ (d j) * (1 - w i * starRingEnd ℂ (w j))⁻¹ * ⟪e j, e i⟫_ℂ) -
          ∑ i, ∑ j, d i * starRingEnd ℂ (d j) * (1 - w i * starRingEnd ℂ (w j))⁻¹ *
            ⟪Θ (z j) (e j), Θ (z i) (e i)⟫_ℂ := by
      simp only [dotProduct, Matrix.mulVec, M_dil, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
        Finset.mul_sum, ← Finset.sum_sub_distrib, d, w]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [starRingEnd_self_apply]
      ring
    have him0 : (star c ⬝ᵥ M_dil r *ᵥ c).im = 0 := by
      have hself : starRingEnd ℂ (star c ⬝ᵥ M_dil r *ᵥ c) = star c ⬝ᵥ M_dil r *ᵥ c := by
        have hij : ∀ i j, starRingEnd ℂ (M_dil r j i) = M_dil r i j := fun i j ↦ by
          simpa [Matrix.conjTranspose_apply, RCLike.star_def] using
            congr_fun (congr_fun hHerm.eq i) j
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
          starRingEnd_self_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hij i j]
        ring
      have him := congr_arg Complex.im hself
      simp only [Complex.conj_im] at him
      linarith
    rw [Complex.nonneg_iff]
    refine ⟨?_, him0.symm⟩
    rw [hquad_eq, Complex.sub_re]
    linarith
  have hlim : Tendsto (fun k : ℕ ↦ M_dil (rSeq k)) atTop
      (𝓝 (Matrix.of fun i j ↦
        (⟪e j, e i⟫_ℂ - ⟪Θ (z j) (e j), Θ (z i) (e i)⟫_ℂ) /
          (1 - z i * starRingEnd ℂ (z j)))) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simp only [M_dil, Matrix.of_apply]
    have hrc_inv : Tendsto (fun k : ℕ ↦ (rSeq k : ℂ)⁻¹) atTop (𝓝 (1 : ℂ)) := by
      have hrc : Tendsto (fun k : ℕ ↦ (rSeq k : ℂ)) atTop (𝓝 (1 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 1).comp hr_tendsto
      simpa using hrc.inv₀ one_ne_zero
    have hzi : Tendsto (fun k : ℕ ↦ z i / (rSeq k : ℂ)) atTop (𝓝 (z i)) := by
      simp_rw [div_eq_mul_inv]
      simpa using (tendsto_const_nhds (x := z i)).mul hrc_inv
    have hzj : Tendsto (fun k : ℕ ↦ starRingEnd ℂ (z j / (rSeq k : ℂ))) atTop
        (𝓝 (starRingEnd ℂ (z j))) := by
      have h1 : Tendsto (fun k : ℕ ↦ z j / (rSeq k : ℂ)) atTop (𝓝 (z j)) := by
        simp_rw [div_eq_mul_inv]
        simpa using (tendsto_const_nhds (x := z j)).mul hrc_inv
      exact (Complex.continuous_conj.tendsto _).comp h1
    have hden_ne : 1 - z i * starRingEnd ℂ (z j) ≠ 0 := by
      intro h0
      have heq : z i * starRingEnd ℂ (z j) = 1 := (sub_eq_zero.mp h0).symm
      have hlt : ‖z i * starRingEnd ℂ (z j)‖ < 1 := by
        calc ‖z i * starRingEnd ℂ (z j)‖ = ‖z i‖ * ‖z j‖ := by simp
          _ < 1 * 1 := mul_lt_mul'' (hz i) (hz j) (norm_nonneg _) (norm_nonneg _)
          _ = 1 := mul_one 1
      rw [heq, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have hden : Tendsto
        (fun k : ℕ ↦ (1 - z i / (rSeq k : ℂ) * starRingEnd ℂ (z j / (rSeq k : ℂ)))⁻¹)
        atTop (𝓝 (1 - z i * starRingEnd ℂ (z j))⁻¹) :=
      (tendsto_const_nhds.sub (hzi.mul hzj)).inv₀ hden_ne
    simp_rw [div_eq_mul_inv]
    exact tendsto_const_nhds.mul hden
  exact isClosed_setOfPred_posSemidef.mem_of_tendsto hlim (Eventually.of_forall hM_psd)

end SchurPick

end Papers.arxiv_2606_09680
