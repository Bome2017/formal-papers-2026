module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Dannemüller, Tim Netzer, "Operator
   Systems in Duality", arXiv:2608.16395, https://arxiv.org/abs/2608.16395. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16395.BoundedOperatorSystem
public import Papers.arxiv_2608_16395.SubsystemsAndQuotients
public import TauCeti.Analysis.InnerProductSpace.UltraweakTopology

import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.MapCLM
import TauCeti.Analysis.Normed.Module.Dual.KreinSmulian

/-!
# Ultraweak-Closed Realizations and Quotient Compactness

Formalization of Theorem 4.6 and Proposition 4.8
(`\label{prop:quotientcompact}`, `duality.tex` Section 4.2, lines 1135–1246) from Markus
Dannemüller and Tim Netzer, *Operator Systems in Duality* (`arXiv:2608.16395`):
- **Theorem 4.6 (`exists_ultraweak_closed_realization`)**: when the order-unit norm unit ball of
  `C` is compact in `WeakBilin hCD.pairing`, there exist a complex Hilbert space `H` and a unital
  complete order embedding `ρ : V →ₗ[ℝ] selfAdjoint (H →L[ℂ] H)` into `boundedOperatorsOpSys H`
  whose image is closed in the ultraweak topology `TauCeti.ContinuousLinearMapUltraweak ℂ H H`.
- **Proposition 4.8 (`isCompact_operatorSystemQuotient_orderUnitBall`)**: for a surjective linear
  map `π : V →ₗ[ℝ] X` whose kernel `K = ker π` is weakly closed with `D.unit ∈ K^\perp` and whose
  quotient operator system from Theorem 3.4 is complete in its order-unit norm, the order-unit norm
  unit ball of `X` is compact in the weak topology induced by `K^\perp`, so Theorem 4.6 applies to
  `X`.

## Main declarations

- `Papers.arxiv_2608_16395.orderUnitNorm_eq_norm_of_isCompleteOrderEmbedding`: isometric property
  of unital complete order embeddings into `ellInftyHerMatOperatorSystem m`.
- `Papers.arxiv_2608_16395.exists_ultraweak_closed_realization`: Theorem 4.6.
- `Papers.arxiv_2608_16395.isCompact_operatorSystemQuotient_orderUnitBall`,
  `Papers.arxiv_2608_16395.exists_ultraweak_closed_realization_operatorSystemQuotient`,
  `Papers.arxiv_2608_16395.isCompact_quotient_orderUnitBall`,
  `Papers.arxiv_2608_16395.exists_ultraweak_closed_realization_quotient`: Proposition 4.8.

## Source correspondence

- `duality.tex`, Section 4.2 (lines 1135–1246).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Filter Function Matrix Set TensorProduct Topology
open scoped ENNReal InnerProduct InnerProductSpace Kronecker MatrixOrder NNReal lp

namespace Papers.arxiv_2608_16395

universe u v

section UltraweakClosedRealization

open scoped ComplexOrder Matrix.Norms.L2Operator

variable {V : Type u} {W : Type v} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Any unital complete order embedding into `ellInftyHerMatOperatorSystem m` is an isometry for
`orderUnitNorm`. -/
theorem orderUnitNorm_eq_norm_of_isCompleteOrderEmbedding {I : Type*} (m : I → ℕ)
    {C : OperatorSystem V} {ρ : V →ₗ[ℝ] lp (fun i : I ↦ HerMat (m i)) ⊤}
    (hunital : C.IsUnital (ellInftyHerMatOperatorSystem m) ρ)
    (hemb : C.IsCompleteOrderEmbedding (ellInftyHerMatOperatorSystem m) ρ) (v : V) :
    ‖ρ v‖ = C.orderUnitNorm v := by
  rw [← ellInftyHerMatOperatorSystem_orderUnitNorm]
  refine le_antisymm ?_ ?_
  · exact OperatorSystem.orderUnitNorm_map_le hunital
      (by rintro a ⟨a₀, ha₀, rfl⟩; rw [← hemb.2 1] at ha₀; exact ha₀) v
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set N := (ellInftyHerMatOperatorSystem m).orderUnitNorm (ρ v)
    have hr : 0 < N + ε := add_pos_of_nonneg_of_pos
      ((ellInftyHerMatOperatorSystem m).orderUnitNorm_nonneg _) hε
    refine orderUnitNorm_le (C.aous 1) hr ?_ ?_
    · rw [C.aous_cone 1, C.aous_unit 1, ← hemb.2 1, PointedCone.mem_comap, map_add, map_smul,
        herUnit_def, herSpaceOneEquiv_apply, ampMap_tmul, ampMap_tmul, hunital]
      have h1 := orderUnitNorm_smul_unit_add_mem ((ellInftyHerMatOperatorSystem m).aous 1)
        (herSpaceOneEquiv _ (ρ v))
      have hdiff : ε • herUnit 1 (ellInftyHerMatOperatorSystem m).unit ∈
          (ellInftyHerMatOperatorSystem m).cone 1 :=
        ((ellInftyHerMatOperatorSystem m).cone 1).smul_mem hε.le
          ((ellInftyHerMatOperatorSystem m).aous 1).unit_mem
      have heq : (N + ε) • herUnit 1 (ellInftyHerMatOperatorSystem m).unit +
          herSpaceOneEquiv _ (ρ v) =
          (N • herUnit 1 (ellInftyHerMatOperatorSystem m).unit + herSpaceOneEquiv _ (ρ v)) +
            ε • herUnit 1 (ellInftyHerMatOperatorSystem m).unit := by
        rw [add_smul]; abel
      change (N + ε) • herUnit 1 (ellInftyHerMatOperatorSystem m).unit +
        herSpaceOneEquiv _ (ρ v) ∈ (ellInftyHerMatOperatorSystem m).cone 1
      rw [heq]
      exact ((ellInftyHerMatOperatorSystem m).cone 1).add_mem h1 hdiff
    · rw [C.aous_cone 1, C.aous_unit 1, ← hemb.2 1, PointedCone.mem_comap, map_sub, map_smul,
        herUnit_def, herSpaceOneEquiv_apply, ampMap_tmul, ampMap_tmul, hunital]
      have h2 := orderUnitNorm_smul_unit_sub_mem ((ellInftyHerMatOperatorSystem m).aous 1)
        (herSpaceOneEquiv _ (ρ v))
      have hdiff : ε • herUnit 1 (ellInftyHerMatOperatorSystem m).unit ∈
          (ellInftyHerMatOperatorSystem m).cone 1 :=
        ((ellInftyHerMatOperatorSystem m).cone 1).smul_mem hε.le
          ((ellInftyHerMatOperatorSystem m).aous 1).unit_mem
      have heq : (N + ε) • herUnit 1 (ellInftyHerMatOperatorSystem m).unit -
          herSpaceOneEquiv _ (ρ v) =
          (N • herUnit 1 (ellInftyHerMatOperatorSystem m).unit - herSpaceOneEquiv _ (ρ v)) +
            ε • herUnit 1 (ellInftyHerMatOperatorSystem m).unit := by
        rw [add_smul]; abel
      change (N + ε) • herUnit 1 (ellInftyHerMatOperatorSystem m).unit -
        herSpaceOneEquiv _ (ρ v) ∈ (ellInftyHerMatOperatorSystem m).cone 1
      rw [heq]
      exact ((ellInftyHerMatOperatorSystem m).cone 1).add_mem h2 hdiff

private abbrev SphereIdx {I : Type*} (m : I → ℕ) :=
  Σ i : I, {u : EuclideanSpace ℂ (Fin (m i)) // ‖u‖ = 1}

private theorem quad_euclideanCLM_le {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ)
    (u : EuclideanSpace ℂ (Fin k)) (hu : ‖u‖ = 1) :
    |(⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin k) M u⟫_ℂ).re| ≤ ‖M‖ := by
  calc |(⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin k) M u⟫_ℂ).re|
      ≤ ‖⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin k) M u⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin k) M u‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin k) M‖ * 1) := by
        rw [hu]
        gcongr
        simpa [hu] using (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin k) M).le_opNorm u
    _ = ‖M‖ := by
        rw [one_mul, mul_one, Matrix.l2_opNorm_toEuclideanCLM]

private def ellInftyHerMatToWeakDual {I : Type*} (m : I → ℕ) :
    lp (fun i : I ↦ HerMat (m i)) ⊤ →ₗ[ℝ]
      WeakDual ℝ (lp (fun _ : SphereIdx m ↦ ℝ) 1) :=
  let toLpInf : lp (fun i : I ↦ HerMat (m i)) ⊤ →ₗ[ℝ] lp (fun _ : SphereIdx m ↦ ℝ) ⊤ :=
    { toFun := fun x ↦
        ⟨fun p ↦ (⟪p.2.1, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m p.1))
          (x p.1 : Matrix (Fin (m p.1)) (Fin (m p.1)) ℂ) p.2.1⟫_ℂ).re,
          memℓp_infty ⟨‖x‖, by
            rintro _ ⟨p, rfl⟩
            change |(⟪p.2.1, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m p.1))
              (x p.1 : Matrix (Fin (m p.1)) (Fin (m p.1)) ℂ) p.2.1⟫_ℂ).re| ≤ ‖x‖
            exact (quad_euclideanCLM_le _ p.2.1 p.2.2).trans
              (lp.norm_apply_le_norm (by simp) x p.1)⟩⟩
      map_add' := fun x y ↦ lp.ext <| funext fun p ↦ by
        change (⟪p.2.1, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m p.1))
          ((x + y) p.1 : Matrix (Fin (m p.1)) (Fin (m p.1)) ℂ) p.2.1⟫_ℂ).re =
          (⟪p.2.1, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m p.1))
            (x p.1 : Matrix (Fin (m p.1)) (Fin (m p.1)) ℂ) p.2.1⟫_ℂ).re +
          (⟪p.2.1, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m p.1))
            (y p.1 : Matrix (Fin (m p.1)) (Fin (m p.1)) ℂ) p.2.1⟫_ℂ).re
        simp [AddSubgroup.coe_add, map_add, inner_add_right]
      map_smul' := fun r x ↦ lp.ext <| funext fun p ↦ by
        change (⟪p.2.1, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m p.1))
          ((r • x) p.1 : Matrix (Fin (m p.1)) (Fin (m p.1)) ℂ) p.2.1⟫_ℂ).re =
          r * (⟪p.2.1, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m p.1))
            (x p.1 : Matrix (Fin (m p.1)) (Fin (m p.1)) ℂ) p.2.1⟫_ℂ).re
        have hval : ((r • x) p.1 : Matrix (Fin (m p.1)) (Fin (m p.1)) ℂ) =
            (r : ℂ) • (x p.1 : Matrix (Fin (m p.1)) (Fin (m p.1)) ℂ) := by
          change r • (x p.1 : Matrix (Fin (m p.1)) (Fin (m p.1)) ℂ) = _
          exact (IsScalarTower.algebraMap_smul ℂ r _).symm
        rw [hval, map_smul, smul_apply, inner_smul_right,
          Complex.re_ofReal_mul] }
  StrongDual.toWeakDual.toLinearMap.comp
    ((lp.dualEquiv ℝ (SphereIdx m) ⊤ 1 (by simp)).toLinearMap.comp toLpInf)

private theorem norm_ellInftyHerMatToWeakDual {I : Type*} (m : I → ℕ)
    (x : lp (fun i : I ↦ HerMat (m i)) ⊤) :
    ‖WeakDual.toStrongDual (ellInftyHerMatToWeakDual m x)‖ = ‖x‖ := by
  let qx : lp (fun _ : SphereIdx m ↦ ℝ) ⊤ :=
    ⟨fun p ↦ (⟪p.2.1, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m p.1))
      (x p.1 : Matrix (Fin (m p.1)) (Fin (m p.1)) ℂ) p.2.1⟫_ℂ).re,
      memℓp_infty ⟨‖x‖, by
        rintro _ ⟨p, rfl⟩
        change |(⟪p.2.1, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m p.1))
          (x p.1 : Matrix (Fin (m p.1)) (Fin (m p.1)) ℂ) p.2.1⟫_ℂ).re| ≤ ‖x‖
        exact (quad_euclideanCLM_le _ p.2.1 p.2.2).trans
          (lp.norm_apply_le_norm (by simp) x p.1)⟩⟩
  have heq : WeakDual.toStrongDual (ellInftyHerMatToWeakDual m x) =
      (lp.dualEquiv ℝ (SphereIdx m) ⊤ 1 (by simp)) qx := rfl
  rw [heq, LinearIsometryEquiv.norm_map]
  refine le_antisymm ?_ ?_
  · refine lp.norm_le_of_forall_le (norm_nonneg x) fun ⟨i, u⟩ ↦ ?_
    change |(⟪u.1, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i))
      (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ) u.1⟫_ℂ).re| ≤ ‖x‖
    exact (quad_euclideanCLM_le _ u.1 u.2).trans (lp.norm_apply_le_norm (by simp) x i)
  · set R := ‖qx‖
    refine lp.norm_le_of_forall_le (norm_nonneg _) fun i ↦ ?_
    refine norm_le_of_posSemidef_smul_one_add_sub (x i).2 (norm_nonneg _) ?_ ?_
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      have hR1 : (R • (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
      refine ⟨hR1.add (x i).2, fun w ↦ ?_⟩
      by_cases hw : w = 0
      · subst hw; simp
      · let ew : EuclideanSpace ℂ (Fin (m i)) := WithLp.toLp 2 w
        have hew : ew ≠ 0 := fun h0 ↦ hw (congrArg WithLp.ofLp h0)
        let u : EuclideanSpace ℂ (Fin (m i)) := (‖ew‖⁻¹) • ew
        have hu : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hew)),
            inv_mul_cancel₀ (norm_pos_iff.mpr hew).ne']
        have hquad_u : |(⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i))
            (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ) u⟫_ℂ).re| ≤ R := by
          simpa [qx, R] using lp.norm_apply_le_norm (by simp) qx ⟨i, ⟨u, hu⟩⟩
        have him : (star w ⬝ᵥ ((R • (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ) +
            (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ)) *ᵥ w)).im = 0 := by
          have hxi : (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ)ᴴ =
              (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ) := (x i).2
          rw [← Complex.conj_eq_iff_im, ← RCLike.star_def]
          conv_lhs =>
            rw [star_dotProduct, star_mulVec, Matrix.conjTranspose_add, hR1.eq, hxi,
              star_star, ← dotProduct_mulVec]
        rw [Complex.nonneg_iff]
        refine ⟨?_, him.symm⟩
        have hscale :
            (star w ⬝ᵥ ((R • (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ) +
              (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ)) *ᵥ w)).re =
            ‖ew‖ ^ 2 * (R + (⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i))
              (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ) u⟫_ℂ).re) := by
          have h1 : star w ⬝ᵥ ((R • (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ) +
              (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ)) *ᵥ w) =
              ((‖ew‖ : ℂ) ^ 2) * (star u.ofLp ⬝ᵥ ((R • (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ) +
                (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ)) *ᵥ u.ofLp)) := by
            have hw_u : w = (‖ew‖ : ℂ) • u.ofLp := by
              have hsc : (‖ew‖ : ℝ) • u = ew := by
                simp [u, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hew).ne']
              calc w = ew.ofLp := rfl
                _ = ((‖ew‖ : ℝ) • u).ofLp := congrArg WithLp.ofLp hsc.symm
                _ = (‖ew‖ : ℂ) • u.ofLp := by ext j; simp [Complex.real_smul]
            conv_lhs => rw [hw_u]
            simp only [star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul,
              Complex.star_def, Complex.conj_ofReal]
            ring
          rw [h1]
          have hinner_u : star u.ofLp ⬝ᵥ ((R • (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ) +
              (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ)) *ᵥ u.ofLp) =
              (R : ℂ) + ⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i))
                (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ) u⟫_ℂ := by
            have hmulVec : (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i))
                (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ) u).ofLp =
                (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ) *ᵥ u.ofLp := rfl
            rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
              Matrix.one_mulVec, ← hmulVec, dotProduct_comm (star u.ofLp) u.ofLp,
              dotProduct_comm (star u.ofLp) _,
              ← EuclideanSpace.inner_eq_star_dotProduct,
              ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, hu]
            simp [Complex.real_smul]
          rw [hinner_u]
          simp [sq, Complex.mul_re]
        rw [hscale]
        have := (abs_le.mp hquad_u).1
        exact mul_nonneg (sq_nonneg _) (by linarith)
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      have hR1 : (R • (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
      refine ⟨hR1.sub (x i).2, fun w ↦ ?_⟩
      by_cases hw : w = 0
      · subst hw; simp
      · let ew : EuclideanSpace ℂ (Fin (m i)) := WithLp.toLp 2 w
        have hew : ew ≠ 0 := fun h0 ↦ hw (congrArg WithLp.ofLp h0)
        let u : EuclideanSpace ℂ (Fin (m i)) := (‖ew‖⁻¹) • ew
        have hu : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hew)),
            inv_mul_cancel₀ (norm_pos_iff.mpr hew).ne']
        have hquad_u : |(⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i))
            (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ) u⟫_ℂ).re| ≤ R := by
          simpa [qx, R] using lp.norm_apply_le_norm (by simp) qx ⟨i, ⟨u, hu⟩⟩
        have him : (star w ⬝ᵥ ((R • (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ) -
            (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ)) *ᵥ w)).im = 0 := by
          have hxi : (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ)ᴴ =
              (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ) := (x i).2
          rw [← Complex.conj_eq_iff_im, ← RCLike.star_def]
          conv_lhs =>
            rw [star_dotProduct, star_mulVec, Matrix.conjTranspose_sub, hR1.eq, hxi,
              star_star, ← dotProduct_mulVec]
        rw [Complex.nonneg_iff]
        refine ⟨?_, him.symm⟩
        have hscale :
            (star w ⬝ᵥ ((R • (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ) -
              (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ)) *ᵥ w)).re =
            ‖ew‖ ^ 2 * (R - (⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i))
              (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ) u⟫_ℂ).re) := by
          have h1 : star w ⬝ᵥ ((R • (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ) -
              (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ)) *ᵥ w) =
              ((‖ew‖ : ℂ) ^ 2) * (star u.ofLp ⬝ᵥ ((R • (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ) -
                (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ)) *ᵥ u.ofLp)) := by
            have hw_u : w = (‖ew‖ : ℂ) • u.ofLp := by
              have hsc : (‖ew‖ : ℝ) • u = ew := by
                simp [u, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hew).ne']
              calc w = ew.ofLp := rfl
                _ = ((‖ew‖ : ℝ) • u).ofLp := congrArg WithLp.ofLp hsc.symm
                _ = (‖ew‖ : ℂ) • u.ofLp := by ext j; simp [Complex.real_smul]
            conv_lhs => rw [hw_u]
            simp only [star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul,
              Complex.star_def, Complex.conj_ofReal]
            ring
          rw [h1]
          have hinner_u : star u.ofLp ⬝ᵥ ((R • (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ) -
              (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ)) *ᵥ u.ofLp) =
              (R : ℂ) - ⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i))
                (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ) u⟫_ℂ := by
            have hmulVec : (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i))
                (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ) u).ofLp =
                (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ) *ᵥ u.ofLp := rfl
            rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
              Matrix.one_mulVec, ← hmulVec, dotProduct_comm (star u.ofLp) u.ofLp,
              dotProduct_comm (star u.ofLp) _,
              ← EuclideanSpace.inner_eq_star_dotProduct,
              ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, hu]
            simp [Complex.real_smul]
          rw [hinner_u]
          simp [sq, Complex.mul_re]
        rw [hscale]
        have := (abs_le.mp hquad_u).2
        exact mul_nonneg (sq_nonneg _) (by linarith)

private theorem isClosed_range_ellInftyHerMatToWeakDual
    {C : OperatorSystem V} {D : OperatorSystem W} (hCD : OperatorSystemDuality C D)
    (hcomp : IsCompact (X := WeakBilin hCD.pairing)
      ((toWeakBilin hCD.pairing) '' {v : V | C.orderUnitNorm v ≤ 1}))
    {I : Type*} (m : I → ℕ) (ρ₀ : V →ₗ[ℝ] lp (fun i : I ↦ HerMat (m i)) ⊤)
    (hunital : C.IsUnital (ellInftyHerMatOperatorSystem m) ρ₀)
    (hemb : C.IsCompleteOrderEmbedding (ellInftyHerMatOperatorSystem m) ρ₀)
    (hcont : ∀ i : I, Continuous (fun v : WeakBilin hCD.pairing ↦
      ρ₀ ((toWeakBilin hCD.pairing).symm v) i)) :
    IsClosed (X := WeakDual ℝ (lp (fun _ : SphereIdx m ↦ ℝ) 1))
      (LinearMap.range ((ellInftyHerMatToWeakDual m).comp ρ₀) :
        Set (WeakDual ℝ (lp (fun _ : SphereIdx m ↦ ℝ) 1))) := by
  let G : Submodule ℝ (WeakDual ℝ (lp (fun _ : SphereIdx m ↦ ℝ) 1)) :=
    LinearMap.range ((ellInftyHerMatToWeakDual m).comp ρ₀)
  rw [Submodule.isClosed_iff_isClosed_inter_closedBall_zero_one G]
  let φ : WeakBilin hCD.pairing → WeakDual ℝ (lp (fun _ : SphereIdx m ↦ ℝ) 1) :=
    fun v ↦ ellInftyHerMatToWeakDual m (ρ₀ ((toWeakBilin hCD.pairing).symm v))
  have himg : ((G : Set (WeakDual ℝ (lp (fun _ : SphereIdx m ↦ ℝ) 1))) ∩
      WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1) =
      φ '' ((toWeakBilin hCD.pairing) '' {v : V | C.orderUnitNorm v ≤ 1}) := by
    ext f
    simp only [G, mem_inter_iff, SetLike.mem_coe, LinearMap.mem_range, LinearMap.comp_apply,
      mem_preimage, Metric.mem_closedBall, dist_zero_right, mem_image, mem_ofPred_eq, φ]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨v, rfl⟩, hnorm⟩
      rw [norm_ellInftyHerMatToWeakDual,
        orderUnitNorm_eq_norm_of_isCompleteOrderEmbedding m hunital hemb] at hnorm
      exact ⟨toWeakBilin hCD.pairing v, ⟨v, hnorm, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨⟨v, rfl⟩, ?_⟩
      rw [norm_ellInftyHerMatToWeakDual,
        orderUnitNorm_eq_norm_of_isCompleteOrderEmbedding m hunital hemb]
      exact hv
  rw [himg]
  refine (hcomp.image_of_continuousOn ?_).isClosed
  rw [ContinuousOn]
  intro v₀ hv₀
  refine (WeakBilin.tendsto_iff_forall_eval_tendsto
    (topDualPairing ℝ (lp (fun _ : SphereIdx m ↦ ℝ) 1))
    (fun f g hfg ↦ ContinuousLinearMap.ext fun y ↦ DFunLike.congr_fun hfg y)).mpr
    fun y ↦ ?_
  rw [Metric.nhds_basis_ball.tendsto_right_iff]
  intro ε hε
  classical
  rw [eventually_nhdsWithin_iff, eventually_nhds_iff]
  have hy_sum : Summable fun p : SphereIdx m ↦ ‖y p‖ := by
    simpa using (lp.memℓp y).summable (by norm_num)
  have hhas : Filter.Tendsto (fun s : Finset (SphereIdx m) ↦ ∑ p ∈ s, ‖y p‖) Filter.atTop
      (nhds (∑' p : SphereIdx m, ‖y p‖)) := hy_sum.hasSum
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hhas (ε / 3) (by linarith)
  have htail : ∑' p : SphereIdx m, (if p ∈ s then (0 : ℝ) else ‖y p‖) ≤ ε / 3 := by
    have hsplit : ∑' p : SphereIdx m, ‖y p‖ =
        (∑ p ∈ s, ‖y p‖) + ∑' p : SphereIdx m, (if p ∈ s then (0 : ℝ) else ‖y p‖) := by
      rw [← hy_sum.sum_add_tsum_compl (s := s)]
      congr 1
      rw [tsum_subtype (sᶜ : Set (SphereIdx m)) (fun p ↦ ‖y p‖)]
      refine tsum_congr fun p ↦ ?_
      simp [Set.indicator, Set.mem_compl_iff]
    have hs_dist := (hs s le_rfl).le
    rw [Real.dist_eq, abs_sub_le_iff] at hs_dist
    linarith
  let term : SphereIdx m → WeakBilin hCD.pairing → ℝ := fun p v ↦
    (⟪p.2.1, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m p.1))
      (ρ₀ ((toWeakBilin hCD.pairing).symm v) p.1 :
        Matrix (Fin (m p.1)) (Fin (m p.1)) ℂ) p.2.1⟫_ℂ).re * y p
  have hterm_cont : ∀ p : SphereIdx m, Continuous (term p) := fun p ↦ by
    have hlin : Continuous fun A : HerMat (m p.1) ↦
        (⟪p.2.1, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m p.1))
          (A : Matrix (Fin (m p.1)) (Fin (m p.1)) ℂ) p.2.1⟫_ℂ).re := by
      have : FiniteDimensional ℝ (HerMat (m p.1)) := finiteDim_herMat (m p.1)
      let L : HerMat (m p.1) →ₗ[ℝ] ℝ :=
        { toFun := fun A ↦
            (⟪p.2.1, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m p.1))
              (A : Matrix (Fin (m p.1)) (Fin (m p.1)) ℂ) p.2.1⟫_ℂ).re
          map_add' := fun _ _ ↦ by simp [AddSubgroup.coe_add, map_add, inner_add_right]
          map_smul' := fun r A ↦ by
            have hval : ((r • A : HerMat (m p.1)) : Matrix (Fin (m p.1)) (Fin (m p.1)) ℂ) =
                (r : ℂ) • (A : Matrix (Fin (m p.1)) (Fin (m p.1)) ℂ) := by
              change r • (A : Matrix (Fin (m p.1)) (Fin (m p.1)) ℂ) = _
              exact (IsScalarTower.algebraMap_smul ℂ r _).symm
            rw [hval, map_smul, smul_apply, inner_smul_right, Complex.re_ofReal_mul]
            rfl }
      exact L.continuous_of_finiteDimensional
    exact (hlin.comp (hcont p.1)).mul continuous_const
  have hsum_cont : Continuous fun v : WeakBilin hCD.pairing ↦ ∑ p ∈ s, term p v :=
    Finset.induction_on s (by simpa using continuous_const) fun a s' ha ih ↦ by
      simp_rw [Finset.sum_insert ha]
      exact (hterm_cont a).add ih
  have hcont_v₀ := Metric.nhds_basis_ball.tendsto_right_iff.mp
    (continuous_iff_continuousAt.mp hsum_cont v₀) (ε / 3) (by linarith)
  rw [eventually_nhds_iff] at hcont_v₀
  obtain ⟨U, hU, hUopen, hv₀U⟩ := hcont_v₀
  refine ⟨U, fun v hvU hvS ↦ ?_, hUopen, hv₀U⟩
  have hfinite : dist (∑ p ∈ s, term p v) (∑ p ∈ s, term p v₀) < ε / 3 := hU v hvU
  have heval_eq : ∀ w : WeakBilin hCD.pairing,
      (ellInftyHerMatToWeakDual m (ρ₀ ((toWeakBilin hCD.pairing).symm w))) y =
      ∑' p : SphereIdx m, term p w := fun w ↦ by
    dsimp [ellInftyHerMatToWeakDual, term]
    rw [lp.dualEquiv_apply]
  have hterm_summ :
      ∀ w : WeakBilin hCD.pairing, Summable fun p : SphereIdx m ↦ term p w := fun w ↦ by
    refine Summable.of_norm_bounded (hy_sum.mul_left ‖ρ₀ ((toWeakBilin hCD.pairing).symm w)‖)
      fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |(⟪p.2.1, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m p.1))
        (ρ₀ ((toWeakBilin hCD.pairing).symm w) p.1 :
          Matrix (Fin (m p.1)) (Fin (m p.1)) ℂ) p.2.1⟫_ℂ).re| ≤
        ‖ρ₀ ((toWeakBilin hCD.pairing).symm w)‖ :=
      (quad_euclideanCLM_le _ p.2.1 p.2.2).trans
        (lp.norm_apply_le_norm (by simp) (ρ₀ ((toWeakBilin hCD.pairing).symm w)) p.1)
    exact mul_le_mul h1 le_rfl (abs_nonneg _) (norm_nonneg _)
  have hbound_w : ∀ w ∈ (toWeakBilin hCD.pairing) '' {u : V | C.orderUnitNorm u ≤ 1},
      |∑' p : SphereIdx m, (if p ∈ s then (0 : ℝ) else term p w)| ≤ ε / 3 := by
    rintro _ ⟨u, hu, rfl⟩
    have hnorm_u : ‖ρ₀ u‖ ≤ 1 := by
      rw [orderUnitNorm_eq_norm_of_isCompleteOrderEmbedding m hunital hemb]
      exact hu
    have hle : ∀ p : SphereIdx m,
        ‖if p ∈ s then (0 : ℝ) else term p (toWeakBilin hCD.pairing u)‖ ≤
        if p ∈ s then (0 : ℝ) else ‖y p‖ := fun p ↦ by
      by_cases hp : p ∈ s
      · simp [hp]
      · simp only [hp, ↓reduceIte, Real.norm_eq_abs, term, abs_mul]
        have h1 : |(⟪p.2.1, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m p.1))
            (ρ₀ u p.1 : Matrix (Fin (m p.1)) (Fin (m p.1)) ℂ) p.2.1⟫_ℂ).re| ≤ 1 :=
          ((quad_euclideanCLM_le _ p.2.1 p.2.2).trans
            (lp.norm_apply_le_norm (by simp) (ρ₀ u) p.1)).trans hnorm_u
        simpa using mul_le_mul h1 le_rfl (abs_nonneg _) zero_le_one
    have hs1 : Summable fun p : SphereIdx m ↦
        if p ∈ s then (0 : ℝ) else term p (toWeakBilin hCD.pairing u) := by
      refine Summable.of_norm_bounded (hy_sum.congr fun _ ↦ rfl) fun p ↦ ?_
      refine (hle p).trans ?_
      by_cases hp : p ∈ s <;> simp [hp]
    have hs2 : Summable fun p : SphereIdx m ↦ if p ∈ s then (0 : ℝ) else ‖y p‖ := by
      refine Summable.of_nonneg_of_le
        (fun p ↦ by by_cases hp : p ∈ s <;> simp [hp]) (fun p ↦ ?_) hy_sum
      by_cases hp : p ∈ s <;> simp [hp]
    calc |∑' p : SphereIdx m, (if p ∈ s then (0 : ℝ) else term p (toWeakBilin hCD.pairing u))|
        ≤ ∑' p : SphereIdx m, ‖if p ∈ s then (0 : ℝ) else term p (toWeakBilin hCD.pairing u)‖ :=
          norm_tsum_le_tsum_norm hs1.norm
      _ ≤ ∑' p : SphereIdx m, (if p ∈ s then (0 : ℝ) else ‖y p‖) :=
          Summable.tsum_le_tsum hle hs1.norm hs2
      _ ≤ ε / 3 := htail
  have hdecomp_w : ∀ w : WeakBilin hCD.pairing,
      ∑' p : SphereIdx m, term p w =
      (∑ p ∈ s, term p w) + ∑' p : SphereIdx m, (if p ∈ s then (0 : ℝ) else term p w) := fun w ↦ by
    rw [← (hterm_summ w).sum_add_tsum_compl (s := s)]
    congr 1
    rw [tsum_subtype (sᶜ : Set (SphereIdx m)) (fun p ↦ term p w)]
    refine tsum_congr fun p ↦ ?_
    simp [Set.indicator, Set.mem_compl_iff]
  change ((ellInftyHerMatToWeakDual m) (ρ₀ ((toWeakBilin hCD.pairing).symm v))) y ∈
    Metric.ball
      (((ellInftyHerMatToWeakDual m) (ρ₀ ((toWeakBilin hCD.pairing).symm v₀))) y) ε
  rw [heval_eq v, heval_eq v₀, hdecomp_w v, hdecomp_w v₀, Metric.mem_ball, Real.dist_eq]
  rw [Real.dist_eq] at hfinite
  have hv_tail := hbound_w v hvS
  have hv₀_tail := hbound_w v₀ hv₀
  have htri : |((∑ p ∈ s, term p v) + ∑' p, if p ∈ s then 0 else term p v) -
      ((∑ p ∈ s, term p v₀) + ∑' p, if p ∈ s then 0 else term p v₀)| ≤
      |(∑ p ∈ s, term p v) - ∑ p ∈ s, term p v₀| +
      |∑' p, if p ∈ s then 0 else term p v| + |∑' p, if p ∈ s then 0 else term p v₀| := by
    calc |((∑ p ∈ s, term p v) + ∑' p, if p ∈ s then 0 else term p v) -
          ((∑ p ∈ s, term p v₀) + ∑' p, if p ∈ s then 0 else term p v₀)|
        = |((∑ p ∈ s, term p v) - ∑ p ∈ s, term p v₀) +
            ((∑' p, if p ∈ s then 0 else term p v) -
              ∑' p, if p ∈ s then 0 else term p v₀)| := by ring_nf
      _ ≤ |(∑ p ∈ s, term p v) - ∑ p ∈ s, term p v₀| +
            |(∑' p, if p ∈ s then 0 else term p v) -
              ∑' p, if p ∈ s then 0 else term p v₀| := abs_add_le _ _
      _ ≤ |(∑ p ∈ s, term p v) - ∑ p ∈ s, term p v₀| +
            (|∑' p, if p ∈ s then 0 else term p v| +
              |∑' p, if p ∈ s then 0 else term p v₀|) :=
            add_le_add_right (abs_sub _ _) _
      _ = _ := by ring
  linarith

private theorem isClosed_ultraweak_range_blockDiag
    {C : OperatorSystem V} {D : OperatorSystem W} (hCD : OperatorSystemDuality C D)
    (hcomp : IsCompact (X := WeakBilin hCD.pairing)
      ((toWeakBilin hCD.pairing) '' {v : V | C.orderUnitNorm v ≤ 1}))
    {I : Type*} (m : I → ℕ) (ρ₀ : V →ₗ[ℝ] lp (fun i : I ↦ HerMat (m i)) ⊤)
    (hunital : C.IsUnital (ellInftyHerMatOperatorSystem m) ρ₀)
    (hemb : C.IsCompleteOrderEmbedding (ellInftyHerMatOperatorSystem m) ρ₀)
    (hcont : ∀ i : I, Continuous (fun v : WeakBilin hCD.pairing ↦
      ρ₀ ((toWeakBilin hCD.pairing).symm v) i)) :
    IsClosed (X := TauCeti.ContinuousLinearMapUltraweak ℂ (BlockHilbert m) (BlockHilbert m))
      ((fun T : selfAdjoint (BlockHilbert m →L[ℂ] BlockHilbert m) ↦
          TauCeti.ContinuousLinearMapUltraweak.ofCLM (T : BlockHilbert m →L[ℂ] BlockHilbert m)) ''
        (Set.range ((blockDiagLinear m).comp ρ₀))) := by
  classical
  let UW := TauCeti.ContinuousLinearMapUltraweak ℂ (BlockHilbert m) (BlockHilbert m)
  let toUW : selfAdjoint (BlockHilbert m →L[ℂ] BlockHilbert m) → UW :=
    fun T ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM (T : BlockHilbert m →L[ℂ] BlockHilbert m)
  rw [← closure_subset_iff_isClosed]
  intro T₀ hT₀
  have hWOT_cl : ContinuousLinearMapWOT.ofCLM T₀.toCLM ∈
      closure
        ((fun T : UW ↦ ContinuousLinearMapWOT.ofCLM T.toCLM) ''
          (toUW '' Set.range ((blockDiagLinear m).comp ρ₀))) :=
    image_closure_subset_closure_image TauCeti.ContinuousLinearMapUltraweak.continuous_toWOT
      (mem_image_of_mem _ hT₀)
  let e : ∀ (i : I) (j : Fin (m i)), BlockHilbert m := fun i j ↦
    ⟨lp.single 2 i (EuclideanSpace.single j 1)⟩
  have he_inner : ∀ (i : I) (j : Fin (m i)) (f : BlockHilbert m),
      ⟪e i j, f⟫_ℂ = (f.toLp i).ofLp j := fun i j f ↦ by
    change ⟪lp.single 2 i (EuclideanSpace.single j 1), f.toLp⟫_ℂ = _
    simp [lp.inner_single_left, EuclideanSpace.inner_single_left]
  have hselfAdj : ∀ (i : I) (j k : Fin (m i)),
      star ⟪e i k, T₀.toCLM (e i j)⟫_ℂ = ⟪e i j, T₀.toCLM (e i k)⟫_ℂ := by
    intro i j k
    have hclosed :
        IsClosed {S : _root_.ContinuousLinearMapWOT (σ := RingHom.id ℂ)
            (BlockHilbert m) (BlockHilbert m) |
          star ⟪e i k, S.toCLM (e i j)⟫_ℂ = ⟪e i j, S.toCLM (e i k)⟫_ℂ} :=
      isClosed_eq
        (continuous_star.comp
          (ContinuousLinearMapWOT.continuous_inner_apply continuous_id
            (x := e i j) (y := e i k)))
        (ContinuousLinearMapWOT.continuous_inner_apply continuous_id
          (x := e i k) (y := e i j))
    refine closure_minimal ?_ hclosed hWOT_cl
    rintro _ ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, rfl⟩
    simp only [mem_ofPred_eq, toUW, LinearMap.comp_apply]
    have hsa : ((blockDiagLinear m (ρ₀ v) : BlockHilbert m →L[ℂ] BlockHilbert m)).IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (blockDiagLinear m (ρ₀ v)).2
    rw [Complex.star_def, inner_conj_symm]
    exact hsa (e i j) (e i k)
  have hoffDiag : ∀ (i₁ i₂ : I), i₁ ≠ i₂ → ∀ (j₁ : Fin (m i₁)) (j₂ : Fin (m i₂)),
      ⟪e i₁ j₁, T₀.toCLM (e i₂ j₂)⟫_ℂ = 0 := by
    intro i₁ i₂ hi j₁ j₂
    have hclosed :
        IsClosed {S : _root_.ContinuousLinearMapWOT (σ := RingHom.id ℂ)
            (BlockHilbert m) (BlockHilbert m) |
          ⟪e i₁ j₁, S.toCLM (e i₂ j₂)⟫_ℂ = 0} :=
      isClosed_eq
        (ContinuousLinearMapWOT.continuous_inner_apply continuous_id
          (x := e i₂ j₂) (y := e i₁ j₁))
        continuous_const
    refine closure_minimal ?_ hclosed hWOT_cl
    rintro _ ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, rfl⟩
    simp only [mem_ofPred_eq, toUW, LinearMap.comp_apply, he_inner]
    have hbd :
        ((blockDiagLinear m (ρ₀ v) : BlockHilbert m →L[ℂ] BlockHilbert m) (e i₂ j₂)).toLp i₁ =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i₁))
            (ρ₀ v i₁ : Matrix (Fin (m i₁)) (Fin (m i₁)) ℂ) ((e i₂ j₂).toLp i₁) :=
      blockDiagOp_toLp_apply m (ρ₀ v) (e i₂ j₂) i₁
    have he0 : (e i₂ j₂).toLp i₁ = 0 := by
      change (lp.single (E := fun j'' : I ↦ EuclideanSpace ℂ (Fin (m j''))) 2 i₂
        (EuclideanSpace.single j₂ 1)) i₁ = 0
      exact Pi.single_eq_of_ne hi _
    rw [hbd, he0, map_zero]
    rfl
  let M_mat : ∀ i : I, Matrix (Fin (m i)) (Fin (m i)) ℂ := fun i ↦
    Matrix.of fun j k ↦ ⟪e i j, T₀.toCLM (e i k)⟫_ℂ
  have hM_herm : ∀ i : I, (M_mat i).IsHermitian := fun i ↦ by
    ext j k
    simpa [M_mat, conjTranspose_apply, Matrix.of_apply] using hselfAdj i j k
  have hM_norm : ∀ i : I, ‖M_mat i‖ ≤ ‖T₀.toCLM‖ := fun i ↦ by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i)) (M_mat i)).opNorm_le_bound
      (norm_nonneg _) fun u ↦ ?_
    let fu : BlockHilbert m := ⟨lp.single 2 i u⟩
    have hcoeff : ∀ j : Fin (m i),
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i)) (M_mat i) u).ofLp j =
          ((T₀.toCLM fu).toLp i).ofLp j := fun j ↦ by
      rw [← he_inner i j (T₀.toCLM fu)]
      change ∑ k : Fin (m i), ⟪e i j, T₀.toCLM (e i k)⟫_ℂ * u.ofLp k = _
      have hfu_eq : fu = ∑ k : Fin (m i), u.ofLp k • e i k := by
        apply BlockHilbert.ext
        change lp.single (E := fun j'' : I ↦ EuclideanSpace ℂ (Fin (m j''))) 2 i u =
          BlockHilbert.toLpEquiv (∑ k : Fin (m i), u.ofLp k • e i k)
        rw [map_sum]
        apply lp.ext
        funext i'
        by_cases hi : i' = i
        · subst hi
          apply PiLp.ext; intro j'
          rw [lp.single_apply, Pi.single_eq_same]
          change u.ofLp j' =
            ((∑ k : Fin (m i'), BlockHilbert.toLpEquiv (u.ofLp k • e i' k)) i').ofLp j'
          rw [lp.coeFn_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
          have hterm : ∀ k : Fin (m i'),
              ((BlockHilbert.toLpEquiv (u.ofLp k • e i' k)) i').ofLp j' =
                if k = j' then u.ofLp k else 0 := fun k ↦ by
            have h1 : BlockHilbert.toLpEquiv (u.ofLp k • e i' k) =
                u.ofLp k • lp.single (E := fun j'' : I ↦ EuclideanSpace ℂ (Fin (m j''))) 2 i'
                  (EuclideanSpace.single k 1) := rfl
            rw [h1, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_eq_same]
            by_cases hkj : k = j'
            · subst hkj
              simp [PiLp.smul_apply, EuclideanSpace.single]
            · simp [PiLp.smul_apply, EuclideanSpace.single, hkj, Ne.symm hkj]
          rw [Finset.sum_congr rfl fun k _ ↦ hterm k,
            Finset.sum_ite_eq' Finset.univ j' (fun k ↦ u.ofLp k)]
          simp
        · change Pi.single (M := fun j'' : I ↦ EuclideanSpace ℂ (Fin (m j''))) i u i' =
            (∑ k : Fin (m i), BlockHilbert.toLpEquiv (u.ofLp k • e i k)) i'
          rw [Pi.single_eq_of_ne hi, lp.coeFn_sum, Finset.sum_apply]
          symm
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have h1 : BlockHilbert.toLpEquiv (u.ofLp k • e i k) =
              u.ofLp k • lp.single (E := fun j'' : I ↦ EuclideanSpace ℂ (Fin (m j''))) 2 i
                (EuclideanSpace.single k 1) := rfl
          rw [h1, lp.coeFn_smul, Pi.smul_apply]
          change u.ofLp k • Pi.single (M := fun j'' : I ↦ EuclideanSpace ℂ (Fin (m j''))) i
            (EuclideanSpace.single k 1) i' = 0
          rw [Pi.single_eq_of_ne hi, smul_zero]
      conv_rhs => rw [hfu_eq]
      simp only [map_sum, map_smul, inner_sum, inner_smul_right]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have hvec_eq :
        Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i)) (M_mat i) u = (T₀.toCLM fu).toLp i :=
      PiLp.ext hcoeff
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i)) (M_mat i) u‖
        = ‖(T₀.toCLM fu).toLp i‖ := by rw [hvec_eq]
      _ ≤ ‖(T₀.toCLM fu).toLp‖ := lp.norm_apply_le_norm (by simp) (T₀.toCLM fu).toLp i
      _ = ‖T₀.toCLM fu‖ := BlockHilbert.toLpEquiv.norm_map (T₀.toCLM fu)
      _ ≤ ‖T₀.toCLM‖ * ‖fu‖ := T₀.toCLM.le_opNorm fu
      _ = ‖T₀.toCLM‖ * ‖u‖ := by
          rw [← BlockHilbert.toLpEquiv.norm_map fu]
          change ‖T₀.toCLM‖ *
            ‖lp.single (E := fun j'' : I ↦ EuclideanSpace ℂ (Fin (m j''))) 2 i u‖ = ‖T₀.toCLM‖ * ‖u‖
          rw [lp.norm_single (by norm_num)]
  let x₀ : lp (fun i : I ↦ HerMat (m i)) ⊤ :=
    ⟨fun i ↦ ⟨M_mat i, hM_herm i⟩, memℓp_infty ⟨‖T₀.toCLM‖, by
      rintro _ ⟨i, rfl⟩
      exact hM_norm i⟩⟩
  have hT₀_eq : T₀ = toUW (blockDiagLinear m x₀) := by
    apply TauCeti.ContinuousLinearMapUltraweak.ext
    apply ContinuousLinearMap.ext
    intro f
    apply BlockHilbert.ext
    apply lp.ext
    funext i₁
    apply PiLp.ext
    intro j₁
    let g : BlockHilbert m := ContinuousLinearMap.adjoint T₀.toCLM (e i₁ j₁)
    have hT0_coeff : ((T₀.toCLM f).toLp i₁).ofLp j₁ = ∑' i₂ : I, ⟪g.toLp i₂, f.toLp i₂⟫_ℂ := by
      rw [← he_inner i₁ j₁ (T₀.toCLM f), ← ContinuousLinearMap.adjoint_inner_left]
      exact lp.inner_eq_tsum g.toLp f.toLp
    have hg_coeff : ∀ (i₂ : I) (k : Fin (m i₂)),
        star ((g.toLp i₂).ofLp k) = ⟪e i₁ j₁, T₀.toCLM (e i₂ k)⟫_ℂ := fun i₂ k ↦ by
      have h1 : ⟪g, e i₂ k⟫_ℂ = star ((g.toLp i₂).ofLp k) := by
        rw [← inner_conj_symm, he_inner i₂ k g, RCLike.star_def]
      rw [← h1, ContinuousLinearMap.adjoint_inner_left]
    have hbd :
        ((blockDiagLinear m x₀ : BlockHilbert m →L[ℂ] BlockHilbert m) f).toLp i₁ =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i₁))
            (x₀ i₁ : Matrix (Fin (m i₁)) (Fin (m i₁)) ℂ) (f.toLp i₁) :=
      blockDiagOp_toLp_apply m x₀ f i₁
    rw [hT0_coeff, hbd, tsum_eq_single i₁]
    · simp only [Matrix.ofLp_toEuclideanCLM, mulVec, dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply, x₀, M_mat, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hg_coeff i₁ k, mul_comm]
    · intro i₂ hi₂
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have h0 : star ((g.toLp i₂).ofLp k) = 0 := by
        rw [hg_coeff i₂ k, hoffDiag i₁ i₂ hi₂.symm j₁ k]
      rw [h0, mul_zero]
  have hx₀_cl : ellInftyHerMatToWeakDual m x₀ ∈
      closure (X := WeakDual ℝ (lp (fun _ : SphereIdx m ↦ ℝ) 1))
        (LinearMap.range ((ellInftyHerMatToWeakDual m).comp ρ₀) :
          Set (WeakDual ℝ (lp (fun _ : SphereIdx m ↦ ℝ) 1))) := by
    rw [mem_closure_iff]
    intro U hU hx₀U
    have hnhds : U ∈ @nhds (WeakDual ℝ (lp (fun _ : SphereIdx m ↦ ℝ) 1))
        (TopologicalSpace.induced
          (fun f : WeakDual ℝ (lp (fun _ : SphereIdx m ↦ ℝ) 1) ↦ fun y ↦ f y)
          Pi.topologicalSpace)
        (ellInftyHerMatToWeakDual m x₀) := hU.mem_nhds hx₀U
    rw [nhds_induced, Filter.mem_comap] at hnhds
    obtain ⟨V_pi, hV_pi, hV_sub⟩ := hnhds
    rw [nhds_pi] at hV_pi
    obtain ⟨⟨s, ε⟩, ⟨hs_fin, hε⟩, hpi_sub⟩ :=
      (Filter.hasBasis_pi fun _ ↦ Metric.nhds_basis_ball).mem_iff.mp hV_pi
    have hex_uw : ∀ y : lp (fun _ : SphereIdx m ↦ ℝ) 1,
        ∃ (ξ η : ℓ²(ℕ, BlockHilbert m)),
          ∀ x : lp (fun i : I ↦ HerMat (m i)) ⊤,
            (ellInftyHerMatToWeakDual m x) y =
              (∑' n : ℕ, ⟪η n, (blockDiagOp m x) (ξ n)⟫_ℂ).re := by
      intro y
      by_cases hy0 : y = 0
      · subst hy0
        refine ⟨0, 0, fun x ↦ by simp⟩
      · have hy_sum : Summable fun p : SphereIdx m ↦ ‖y p‖ := by
          simpa using (lp.memℓp y).summable (by norm_num)
        have hsupp_cnt : (Function.support (fun p : SphereIdx m ↦ y p)).Countable := by
          have h := hy_sum.countable_support
          convert h using 1
          ext p
          simp
        have hsupp_ne : (Function.support (fun p : SphereIdx m ↦ y p)).Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty] at hempty
          apply hy0
          apply lp.ext
          funext p
          by_contra hp
          have : p ∈ Function.support (fun q : SphereIdx m ↦ y q) := hp
          rw [hempty] at this
          exact this
        obtain ⟨σ, hσ⟩ := hsupp_cnt.exists_eq_range hsupp_ne
        let liftVec : ∀ p : SphereIdx m, BlockHilbert m := fun p ↦ ⟨lp.single 2 p.1 p.2.1⟩
        have hlift_norm : ∀ p : SphereIdx m, ‖liftVec p‖ = 1 := fun p ↦ by
          rw [← BlockHilbert.toLpEquiv.norm_map]
          change ‖lp.single (E := fun i' : I ↦ EuclideanSpace ℂ (Fin (m i'))) 2 p.1 p.2.1‖ = 1
          rw [lp.norm_single (by norm_num), p.2.2]
        have hlift_inner : ∀ (x : lp (fun i : I ↦ HerMat (m i)) ⊤) (p : SphereIdx m),
            ⟪liftVec p, blockDiagOp m x (liftVec p)⟫_ℂ =
              ⟪p.2.1, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m p.1))
                (x p.1 : Matrix (Fin (m p.1)) (Fin (m p.1)) ℂ) p.2.1⟫_ℂ := fun x p ↦ by
          change ⟪lp.single (E := fun i' : I ↦ EuclideanSpace ℂ (Fin (m i'))) 2 p.1 p.2.1,
            (blockDiagOp m x (liftVec p)).toLp⟫_ℂ = _
          rw [lp.inner_single_left, blockDiagOp_toLp_apply]
          have hself : (liftVec p).toLp p.1 = p.2.1 := by
            change (lp.single (E := fun i' : I ↦ EuclideanSpace ℂ (Fin (m i'))) 2 p.1 p.2.1) p.1 =
              p.2.1
            rw [lp.single_apply, Pi.single_eq_same]
          rw [hself]
        let isFirst (n : ℕ) : Prop := ∀ k < n, σ k ≠ σ n
        have : DecidablePred isFirst := Classical.decPred isFirst
        let a_n : ℕ → ℝ := fun n ↦ if isFirst n then y (σ n) else 0
        have ha_summ : Summable fun n : ℕ ↦ ‖a_n n‖ := by
          have hinj : Set.InjOn σ {n : ℕ | isFirst n} := fun n₁ hn₁ n₂ hn₂ heq ↦ by
            rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
            · exact absurd heq (hn₂ n₁ hlt)
            · rfl
            · exact absurd heq.symm (hn₁ n₂ hgt)
          have hsub_summ : Summable fun n : {n : ℕ // isFirst n} ↦ ‖y (σ n.1)‖ :=
            hy_sum.comp_injective fun n₁ n₂ h ↦ Subtype.ext (hinj n₁.2 n₂.2 h)
          have hind_summ : Summable ({n : ℕ | isFirst n}.indicator fun n ↦ ‖y (σ n)‖) :=
            summable_subtype_iff_indicator.mp hsub_summ
          refine hind_summ.congr fun n ↦ ?_
          dsimp [a_n, Set.indicator]
          split_ifs <;> simp
        let ξ_seq : ℕ → BlockHilbert m := fun n ↦
          ((Real.sqrt |a_n n| : ℝ) : ℂ) • liftVec (σ n)
        let η_seq : ℕ → BlockHilbert m := fun n ↦
          (((if 0 ≤ a_n n then (1 : ℝ) else -1) * Real.sqrt |a_n n| : ℝ) : ℂ) • liftVec (σ n)
        have hnorm_ξ : ∀ n : ℕ, ‖ξ_seq n‖ = Real.sqrt |a_n n| := fun n ↦ by
          dsimp only [ξ_seq]
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hlift_norm, mul_one,
            abs_of_nonneg (Real.sqrt_nonneg _)]
        have hnorm_η : ∀ n : ℕ, ‖η_seq n‖ = Real.sqrt |a_n n| := fun n ↦ by
          have hsign : |if 0 ≤ a_n n then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
          dsimp only [η_seq]
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hlift_norm, mul_one,
            abs_mul, hsign, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hξ_mem : Memℓp ξ_seq 2 := by
          rw [memℓp_gen_iff (by norm_num)]
          refine ha_summ.congr fun n ↦ ?_
          rw [hnorm_ξ n, ENNReal.toReal_ofNat, Real.rpow_two, Real.sq_sqrt (abs_nonneg _),
            Real.norm_eq_abs]
        have hη_mem : Memℓp η_seq 2 := by
          rw [memℓp_gen_iff (by norm_num)]
          refine ha_summ.congr fun n ↦ ?_
          rw [hnorm_η n, ENNReal.toReal_ofNat, Real.rpow_two, Real.sq_sqrt (abs_nonneg _),
            Real.norm_eq_abs]
        refine ⟨⟨ξ_seq, hξ_mem⟩, ⟨η_seq, hη_mem⟩, fun x ↦ ?_⟩
        have hterm_n : ∀ n : ℕ,
            (⟪η_seq n, blockDiagOp m x (ξ_seq n)⟫_ℂ).re =
              a_n n * (⟪(σ n).2.1, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m (σ n).1))
                (x (σ n).1 : Matrix (Fin (m (σ n).1)) (Fin (m (σ n).1)) ℂ) (σ n).2.1⟫_ℂ).re :=
          fun n ↦ by
            simp only [ξ_seq, η_seq, map_smul, inner_smul_left, inner_smul_right, hlift_inner,
              Complex.conj_ofReal]
            have hcoeff : ((if 0 ≤ a_n n then (1 : ℝ) else -1) * Real.sqrt |a_n n|) *
                Real.sqrt |a_n n| = a_n n := by
              rw [mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
              split_ifs with h
              · rw [one_mul, abs_of_nonneg h]
              · rw [abs_of_neg (not_le.mp h)]; ring
            have hmul : ((Real.sqrt |a_n n| : ℝ) : ℂ) *
                ((((if 0 ≤ a_n n then (1 : ℝ) else -1) * Real.sqrt |a_n n| : ℝ) : ℂ) *
                  ⟪(σ n).2.1, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m (σ n).1))
                    (x (σ n).1 : Matrix (Fin (m (σ n).1)) (Fin (m (σ n).1)) ℂ) (σ n).2.1⟫_ℂ) =
                ((a_n n : ℝ) : ℂ) *
                  ⟪(σ n).2.1, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m (σ n).1))
                    (x (σ n).1 : Matrix (Fin (m (σ n).1)) (Fin (m (σ n).1)) ℂ) (σ n).2.1⟫_ℂ := by
              rw [← mul_assoc, mul_comm ((Real.sqrt |a_n n| : ℝ) : ℂ),
                ← Complex.ofReal_mul, hcoeff]
            rw [hmul, Complex.re_ofReal_mul]
        have hsumm_c : Summable fun n : ℕ ↦ ⟪η_seq n, blockDiagOp m x (ξ_seq n)⟫_ℂ := by
          refine Summable.of_norm_bounded (ha_summ.mul_left ‖blockDiagOp m x‖) fun n ↦ ?_
          calc ‖⟪η_seq n, blockDiagOp m x (ξ_seq n)⟫_ℂ‖
              ≤ ‖η_seq n‖ * ‖blockDiagOp m x (ξ_seq n)‖ := norm_inner_le_norm _ _
            _ ≤ ‖η_seq n‖ * (‖blockDiagOp m x‖ * ‖ξ_seq n‖) :=
                mul_le_mul_of_nonneg_left ((blockDiagOp m x).le_opNorm _) (norm_nonneg _)
            _ = ‖blockDiagOp m x‖ * ‖a_n n‖ := by
                rw [hnorm_η n, hnorm_ξ n, Real.norm_eq_abs]
                ring_nf
                rw [Real.sq_sqrt (abs_nonneg _)]
                ring
        rw [Complex.re_tsum hsumm_c]
        simp_rw [hterm_n]
        dsimp [ellInftyHerMatToWeakDual]
        rw [lp.dualEquiv_apply]
        let g : SphereIdx m → ℝ := fun p ↦
          (⟪p.2.1, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m p.1))
            (x p.1 : Matrix (Fin (m p.1)) (Fin (m p.1)) ℂ) p.2.1⟫_ℂ).re
        have hbij : ∑' n : ℕ, a_n n * g (σ n) = ∑' p : SphereIdx m, y p * g p := by
          have hex_of : ∀ p : Function.support (fun q : SphereIdx m ↦ y q * g q),
              ∃ n : ℕ, σ n = p.1 := fun p ↦ by
            have hyp : p.1 ∈ Function.support (fun q : SphereIdx m ↦ y q) :=
              fun h0 ↦ p.2 (by simp [h0])
            rw [hσ] at hyp
            exact hyp
          let idx : Function.support (fun q : SphereIdx m ↦ y q * g q) → ℕ :=
            fun p ↦ Nat.find (hex_of p)
          have hσ_idx : ∀ p, σ (idx p) = p.1 := fun p ↦ Nat.find_spec (hex_of p)
          have hfirst_idx : ∀ p, isFirst (idx p) := fun p k hlt heq ↦
            Nat.find_min (hex_of p) hlt (heq.trans (hσ_idx p))
          have ha_idx : ∀ p, a_n (idx p) = y p.1 := fun p ↦ by
            simp [a_n, hfirst_idx p, hσ_idx p]
          refine tsum_eq_tsum_of_ne_zero_bij (fun p ↦ idx p) ?_ ?_ ?_
          · intro p₁ p₂ heq
            exact Subtype.ext ((hσ_idx p₁).symm.trans ((congrArg σ heq).trans (hσ_idx p₂)))
          · intro n hn
            have hn_first : isFirst n := by
              by_contra hnot
              have ha0 : a_n n = 0 := by simp [a_n, hnot]
              exact hn (by simp [ha0])
            have ha_eq : a_n n = y (σ n) := by simp [a_n, hn_first]
            have hp_supp : σ n ∈ Function.support (fun q : SphereIdx m ↦ y q * g q) := by
              rw [Function.mem_support, ← ha_eq]
              exact hn
            refine ⟨⟨σ n, hp_supp⟩, ?_⟩
            have hle1 : idx ⟨σ n, hp_supp⟩ ≤ n :=
              Nat.find_min' (hex_of ⟨σ n, hp_supp⟩) (m := n) rfl
            have hle2 : n ≤ idx ⟨σ n, hp_supp⟩ := by
              by_contra hlt
              exact hn_first _ (not_le.mp hlt) (hσ_idx ⟨σ n, hp_supp⟩)
            exact le_antisymm hle1 hle2
          · intro p
            rw [ha_idx p, hσ_idx p]
        rw [hbij]
        exact tsum_congr fun p ↦ mul_comm _ _
    choose ξ η hξη using hex_uw
    let W_uw : Set UW := ⋂ y ∈ s, {T : UW |
      ‖(∑' n : ℕ, ⟪η y n, T.toCLM (ξ y n)⟫_ℂ).re -
        (∑' n : ℕ, ⟪η y n, T₀.toCLM (ξ y n)⟫_ℂ).re‖ < ε y}
    have hW_open : IsOpen W_uw := by
      refine hs_fin.isOpen_biInter fun y _ ↦ ?_
      have hcont_y : Continuous fun T : UW ↦
          (∑' n : ℕ, ⟪η y n, T.toCLM (ξ y n)⟫_ℂ).re :=
        Complex.continuous_re.comp <|
          (TauCeti.ContinuousLinearMapUltraweak.continuous_inner_ampliation_apply
            (ξ y) (η y)).congr fun T ↦ by
            rw [lp.inner_ampliation_apply]
      exact isOpen_lt (hcont_y.sub continuous_const).norm continuous_const
    have hT₀W : T₀ ∈ W_uw := by
      rw [mem_iInter₂]
      intro y hy
      change ‖(∑' n : ℕ, ⟪η y n, T₀.toCLM (ξ y n)⟫_ℂ).re -
        (∑' n : ℕ, ⟪η y n, T₀.toCLM (ξ y n)⟫_ℂ).re‖ < ε y
      rw [sub_self, norm_zero]
      exact hε y hy
    obtain ⟨T, hTW, ⟨_, ⟨v, rfl⟩, rfl⟩⟩ := mem_closure_iff.mp hT₀ W_uw hW_open hT₀W
    refine ⟨ellInftyHerMatToWeakDual m (ρ₀ v), hV_sub (hpi_sub ?_), ⟨v, rfl⟩⟩
    intro y hy
    have hTy := mem_iInter₂.mp hTW y hy
    rw [hT₀_eq] at hTy
    change dist ((ellInftyHerMatToWeakDual m (ρ₀ v)) y) ((ellInftyHerMatToWeakDual m x₀) y) < ε y
    rw [Real.dist_eq, hξη y (ρ₀ v), hξη y x₀]
    exact hTy
  have hcl_G : IsClosed (X := WeakDual ℝ (lp (fun _ : SphereIdx m ↦ ℝ) 1))
      (LinearMap.range ((ellInftyHerMatToWeakDual m).comp ρ₀) :
        Set (WeakDual ℝ (lp (fun _ : SphereIdx m ↦ ℝ) 1))) :=
    isClosed_range_ellInftyHerMatToWeakDual hCD hcomp m ρ₀ hunital hemb hcont
  obtain ⟨v, hv⟩ := hcl_G.closure_eq ▸ hx₀_cl
  have hx₀_eq : ρ₀ v = x₀ := by
    apply sub_eq_zero.mp
    rw [← norm_le_zero_iff, ← norm_ellInftyHerMatToWeakDual m, map_sub,
      show ellInftyHerMatToWeakDual m (ρ₀ v) = ((ellInftyHerMatToWeakDual m).comp ρ₀) v from rfl,
      hv, sub_self, map_zero, norm_zero]
  rw [hT₀_eq, ← hx₀_eq]
  exact ⟨(blockDiagLinear m).comp ρ₀ v, ⟨v, rfl⟩, rfl⟩

/-- **Theorem 4.6 (`\label{thm:weakstarreal}`, `duality.tex` lines 1135–1189)**: if `(C, D)` is an
operator system duality and the order-unit norm unit ball of `C` is compact in
`WeakBilin hCD.pairing`, then there exist a complex Hilbert space `H` and a unital complete order
embedding `ρ : V →ₗ[ℝ] selfAdjoint (H →L[ℂ] H)` whose image is closed in the ultraweak topology
`TauCeti.ContinuousLinearMapUltraweak ℂ H H`. -/
theorem exists_ultraweak_closed_realization
    {C : OperatorSystem V} {D : OperatorSystem W}
    (hCD : OperatorSystemDuality C D)
    (hcomp : IsCompact (X := WeakBilin hCD.pairing)
      ((toWeakBilin hCD.pairing) '' {v : V | C.orderUnitNorm v ≤ 1})) :
    ∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (ρ : V →ₗ[ℝ] selfAdjoint (H →L[ℂ] H)),
      C.IsUnital (boundedOperatorsOpSys H) ρ ∧
      C.IsCompleteOrderEmbedding (boundedOperatorsOpSys H) ρ ∧
      IsClosed (X := TauCeti.ContinuousLinearMapUltraweak ℂ H H)
        ((fun T : selfAdjoint (H →L[ℂ] H) ↦
            TauCeti.ContinuousLinearMapUltraweak.ofCLM (T : H →L[ℂ] H)) ''
          (Set.range ρ)) := by
  obtain ⟨I, m, ρ₀, hunital₀, hemb₀, hcont₀⟩ :=
    exists_weak_continuous_ellInfty_matrix_realization hCD
  let ρ : V →ₗ[ℝ] selfAdjoint (BlockHilbert m →L[ℂ] BlockHilbert m) :=
    (blockDiagLinear m).comp ρ₀
  have hunital : C.IsUnital (boundedOperatorsOpSys (BlockHilbert m)) ρ := by
    change blockDiagLinear m (ρ₀ C.unit) = (boundedOperatorsOpSys (BlockHilbert m)).unit
    rw [hunital₀]
    exact blockDiagLinear_isUnital m
  have hemb : C.IsCompleteOrderEmbedding (boundedOperatorsOpSys (BlockHilbert m)) ρ := by
    refine ⟨(blockDiagLinear_isCompleteOrderEmbedding m).1.comp hemb₀.1, fun n ↦ ?_⟩
    have hcomp_amp : ampMap n ρ = (ampMap n (blockDiagLinear m)).comp (ampMap n ρ₀) := by
      ext A v
      rfl
    rw [hcomp_amp, ← PointedCone.comap_comap, (blockDiagLinear_isCompleteOrderEmbedding m).2 n,
      hemb₀.2 n]
  exact ⟨BlockHilbert m, inferInstance, inferInstance, inferInstance, ρ, hunital, hemb,
    isClosed_ultraweak_range_blockDiag hCD hcomp m ρ₀ hunital₀ hemb₀ hcont₀⟩

end UltraweakClosedRealization

section QuotientCompactness

variable {V : Type u} {W : Type v} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- **Proposition 4.8 (`\label{prop:quotientcompact}`, `duality.tex` lines 1199–1246, canonical
`V ⧸ K` interface)**: under the hypotheses of Theorem 4.6, if `K ≤ V` is weakly closed with
`D.unit ∈ K^\perp` and `V ⧸ K` is equipped with a quotient operator system `E` in duality with the
subsystem on `K^\perp` (as in Theorem 3.4) and complete for its order-unit norm, then the
order-unit norm unit ball of `V ⧸ K` is compact in the weak topology induced by `K^\perp`. -/
theorem isCompact_quotient_orderUnitBall
    {C : OperatorSystem V} {D : OperatorSystem W}
    (hCD : OperatorSystemDuality C D)
    (hcomp : IsCompact (X := WeakBilin hCD.pairing)
      ((toWeakBilin hCD.pairing) '' {v : V | C.orderUnitNorm v ≤ 1}))
    (K : Submodule ℝ V)
    (hunit : D.unit ∈ annihilatorSubmodule hCD.pairing (K : Set V))
    (E : OperatorSystem (V ⧸ K))
    (hE_duality : OperatorSystemDuality
      (D.comap (annihilatorSubmodule hCD.pairing (K : Set V)).subtype
        Subtype.val_injective ⟨D.unit, hunit⟩ rfl) E)
    (hE_unit : E.unit = K.mkQ C.unit)
    (hpair : ∀ (u : annihilatorSubmodule hCD.pairing (K : Set V)) (v : V),
      hE_duality.pairing u (K.mkQ v) = hCD.pairing v u.1)
    [CompleteSpace (OrderUnitSpace E)] :
    IsCompact (X := WeakBilin hE_duality.pairing.flip)
      ((toWeakBilin hE_duality.pairing.flip) '' {x : V ⧸ K | E.orderUnitNorm x ≤ 1}) := by
  have : CompleteSpace (OrderUnitSpace C) :=
    OrderUnitSpace.completeSpace_of_isCompact_orderUnitBall hCD hcomp
  let U := annihilatorSubmodule hCD.pairing (K : Set V)
  have hmkQ_pos : C.IsMPositive E 1 K.mkQ := by
    rintro _ ⟨a, ha, rfl⟩
    rw [(hE_duality.levelwise_conic 1).1]
    intro u hu
    change 0 ≤ matrixDualPairing hE_duality.pairing 1 u (ampMap 1 K.mkQ a)
    have hpair_a : ∀ (z : HerSpace 1 V) (w : HerSpace 1 U),
        matrixDualPairing hE_duality.pairing 1 w (ampMap 1 K.mkQ z) =
          matrixDualPairing hCD.pairing 1 z (ampMap 1 U.subtype w) := by
      intro z w
      let z' : HerMat 1 ⊗[ℝ] V := z
      let w' : HerMat 1 ⊗[ℝ] U := w
      change matrixDualPairing hE_duality.pairing 1 w' (ampMap 1 K.mkQ z') =
        matrixDualPairing hCD.pairing 1 z' (ampMap 1 U.subtype w')
      induction z' using TensorProduct.inductionOn with
      | tmul A v =>
        induction w' using TensorProduct.inductionOn with
        | tmul B u' =>
          simp only [ampMap_tmul, Submodule.coe_subtype, matrixDualPairing_tmul,
            herTracePairing_symm, hpair]
        | add w₁ w₂ hw₁ hw₂ =>
          rw [map_add, LinearMap.add_apply, map_add, hw₁, hw₂, ← map_add]
      | add z₁ z₂ hz₁ hz₂ =>
        rw [map_add, map_add, map_add, LinearMap.add_apply, hz₁, hz₂]
    rw [hpair_a a u]
    have hu_D : ampMap 1 U.subtype u ∈ D.cone 1 := hu
    rw [(hCD.levelwise_conic 1).1] at hu_D
    exact hu_D ha
  let q : OrderUnitSpace C →L[ℝ] OrderUnitSpace E :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ OrderUnitSpace.equiv E (K.mkQ ((OrderUnitSpace.equiv C).symm v))
        map_add' := fun v₁ v₂ ↦ by simp [map_add]
        map_smul' := fun r v ↦ by simp [map_smul] }
      1
      (fun v ↦ by
        rw [one_mul, OrderUnitSpace.norm_def, OrderUnitSpace.norm_def]
        exact OperatorSystem.orderUnitNorm_map_le hE_unit.symm hmkQ_pos _)
  have hq_apply : ∀ w : OrderUnitSpace C,
      q w = OrderUnitSpace.equiv E (K.mkQ ((OrderUnitSpace.equiv C).symm w)) := fun _ ↦ rfl
  have hq_surj : Function.Surjective q := fun x ↦ by
    obtain ⟨v, hv⟩ := Submodule.mkQ_surjective K ((OrderUnitSpace.equiv E).symm x)
    refine ⟨OrderUnitSpace.equiv C v, ?_⟩
    rw [hq_apply, LinearEquiv.symm_apply_apply, hv, LinearEquiv.apply_symm_apply]
  have hopen : IsOpenMap q := q.isOpenMap hq_surj
  obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp
    (hopen (Metric.ball 0 1) Metric.isOpen_ball) (q 0) ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩
  rw [map_zero] at hδball
  let c : ℝ := 2 / δ
  have hcpos : 0 < c := div_pos two_pos hδpos
  have hsub_ball : {x : V ⧸ K | E.orderUnitNorm x ≤ 1} ⊆
      K.mkQ '' {v : V | C.orderUnitNorm v ≤ c} := by
    intro x hx
    let y : OrderUnitSpace E := (δ / 2) • OrderUnitSpace.equiv E x
    have hy_ball : y ∈ Metric.ball (0 : OrderUnitSpace E) δ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hδpos),
        OrderUnitSpace.norm_def, LinearEquiv.symm_apply_apply]
      calc (δ / 2) * E.orderUnitNorm x ≤ (δ / 2) * 1 :=
            mul_le_mul_of_nonneg_left hx (half_pos hδpos).le
        _ < δ := by linarith
    obtain ⟨v₀, hv₀_ball, hqv₀⟩ := hδball hy_ball
    rw [mem_ball_zero_iff, OrderUnitSpace.norm_def] at hv₀_ball
    let v : V := c • (OrderUnitSpace.equiv C).symm v₀
    refine ⟨v, ?_, ?_⟩
    · change C.orderUnitNorm v ≤ c
      rw [C.orderUnitNorm_smul, abs_of_pos hcpos]
      exact mul_le_of_le_one_right hcpos.le hv₀_ball.le
    · have hqv : K.mkQ v = x := by
        have h1 : K.mkQ ((OrderUnitSpace.equiv C).symm v₀) = (δ / 2) • x := by
          have h := congrArg (OrderUnitSpace.equiv E).symm hqv₀
          simpa [hq_apply, y] using h
        change K.mkQ (c • (OrderUnitSpace.equiv C).symm v₀) = x
        rw [map_smul, h1, smul_smul]
        have hinv : c * (δ / 2) = 1 := by
          dsimp [c]
          field_simp [hδpos.ne']
        rw [hinv, one_smul]
      exact hqv
  have hq_weak_cont : Continuous
      (toWeakBilin hE_duality.pairing.flip ∘ K.mkQ ∘ (toWeakBilin hCD.pairing).symm) := by
    refine WeakBilin.continuous_of_continuous_eval hE_duality.pairing.flip fun u ↦ ?_
    have heq : (fun v : WeakBilin hCD.pairing ↦
        hE_duality.pairing.flip ((toWeakBilin hE_duality.pairing.flip ∘ K.mkQ ∘
          (toWeakBilin hCD.pairing).symm) v) u) =
        fun v : WeakBilin hCD.pairing ↦ hCD.pairing ((toWeakBilin hCD.pairing).symm v) u.1 :=
      funext fun v ↦ hpair u ((toWeakBilin hCD.pairing).symm v)
    rw [heq]
    exact WeakBilin.eval_continuous hCD.pairing u.1
  have hcB_comp : IsCompact (X := WeakBilin hCD.pairing)
      ((toWeakBilin hCD.pairing) '' {v : V | C.orderUnitNorm v ≤ c}) := by
    have himg : ((toWeakBilin hCD.pairing) '' {v : V | C.orderUnitNorm v ≤ c}) =
        (fun z : WeakBilin hCD.pairing ↦ c • z) ''
          ((toWeakBilin hCD.pairing) '' {v : V | C.orderUnitNorm v ≤ 1}) := by
      ext z
      simp only [mem_image, mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨v, hv, rfl⟩
        refine ⟨toWeakBilin hCD.pairing (c⁻¹ • v), ⟨c⁻¹ • v, ?_, rfl⟩, ?_⟩
        · rw [C.orderUnitNorm_smul, abs_of_pos (inv_pos.mpr hcpos), inv_mul_le_iff₀ hcpos, mul_one]
          exact hv
        · rw [← map_smul, smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        refine ⟨c • v, ?_, rfl⟩
        rw [C.orderUnitNorm_smul, abs_of_pos hcpos]
        exact mul_le_of_le_one_right hcpos.le hv
    rw [himg]
    exact hcomp.image (continuous_const_smul c)
  have h_sup_comp : IsCompact (X := WeakBilin hE_duality.pairing.flip)
      ((toWeakBilin hE_duality.pairing.flip) '' (K.mkQ '' {v : V | C.orderUnitNorm v ≤ c})) := by
    have himg : ((toWeakBilin hE_duality.pairing.flip) ''
        (K.mkQ '' {v : V | C.orderUnitNorm v ≤ c})) =
        (toWeakBilin hE_duality.pairing.flip ∘ K.mkQ ∘ (toWeakBilin hCD.pairing).symm) ''
          ((toWeakBilin hCD.pairing) '' {v : V | C.orderUnitNorm v ≤ c}) := by
      ext z
      simp only [mem_image, Function.comp_apply]
      exact ⟨by rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨toWeakBilin hCD.pairing v, ⟨v, hv, rfl⟩, rfl⟩,
        by rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨K.mkQ v, ⟨v, hv, rfl⟩, rfl⟩⟩
    rw [himg]
    exact hcB_comp.image hq_weak_cont
  have hBX_sub : ((toWeakBilin hE_duality.pairing.flip) '' {x : V ⧸ K | E.orderUnitNorm x ≤ 1}) ⊆
      ((toWeakBilin hE_duality.pairing.flip) '' (K.mkQ '' {v : V | C.orderUnitNorm v ≤ c})) :=
    image_mono hsub_ball
  exact h_sup_comp.of_isClosed_subset (isClosed_orderUnitBall hE_duality.symm) hBX_sub

/-- **Proposition 4.8 (corollary, `duality.tex` lines 1208–1209, canonical `V ⧸ K` interface)**:
under the hypotheses of Proposition 4.8, Theorem 4.6 applies to the quotient operator system `E` on
`V ⧸ K`. -/
theorem exists_ultraweak_closed_realization_quotient
    {C : OperatorSystem V} {D : OperatorSystem W}
    (hCD : OperatorSystemDuality C D)
    (hcomp : IsCompact (X := WeakBilin hCD.pairing)
      ((toWeakBilin hCD.pairing) '' {v : V | C.orderUnitNorm v ≤ 1}))
    (K : Submodule ℝ V)
    (hunit : D.unit ∈ annihilatorSubmodule hCD.pairing (K : Set V))
    (E : OperatorSystem (V ⧸ K))
    (hE_duality : OperatorSystemDuality
      (D.comap (annihilatorSubmodule hCD.pairing (K : Set V)).subtype
        Subtype.val_injective ⟨D.unit, hunit⟩ rfl) E)
    (hE_unit : E.unit = K.mkQ C.unit)
    (hpair : ∀ (u : annihilatorSubmodule hCD.pairing (K : Set V)) (v : V),
      hE_duality.pairing u (K.mkQ v) = hCD.pairing v u.1)
    [CompleteSpace (OrderUnitSpace E)] :
    ∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (ρ : (V ⧸ K) →ₗ[ℝ] selfAdjoint (H →L[ℂ] H)),
      E.IsUnital (boundedOperatorsOpSys H) ρ ∧
      E.IsCompleteOrderEmbedding (boundedOperatorsOpSys H) ρ ∧
      IsClosed (X := TauCeti.ContinuousLinearMapUltraweak ℂ H H)
        ((fun T : selfAdjoint (H →L[ℂ] H) ↦
            TauCeti.ContinuousLinearMapUltraweak.ofCLM (T : H →L[ℂ] H)) ''
          (Set.range ρ)) :=
  exists_ultraweak_closed_realization hE_duality.symm
    (isCompact_quotient_orderUnitBall hCD hcomp K hunit E hE_duality hE_unit hpair)

/-- **Proposition 4.8 (`\label{prop:quotientcompact}`, `duality.tex` lines 1199–1246)**: for
operator systems `(C, D)` in duality with weakly compact order-unit ball on `C` and any surjective
linear map `π : V →ₗ[ℝ] X` whose kernel `K = ker π` is weakly closed with `D.unit ∈ K^\perp`, if
the Theorem 3.4 quotient operator system `Q = OperatorSystem.quotient hCD.symm π hπ hK_closed hunit`
on `X` is complete in its order-unit norm, then the order-unit norm unit ball of `X` is compact in
the weak topology induced by `K^\perp`. -/
theorem isCompact_operatorSystemQuotient_orderUnitBall
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    {C : OperatorSystem V} {D : OperatorSystem W}
    (hCD : OperatorSystemDuality C D)
    (hcomp : IsCompact (X := WeakBilin hCD.pairing)
      ((toWeakBilin hCD.pairing) '' {v : V | C.orderUnitNorm v ≤ 1}))
    (π : V →ₗ[ℝ] X) (hπ : Function.Surjective π)
    (hK_closed : IsClosed (X := WeakBilin hCD.pairing)
      ((toWeakBilin hCD.pairing) '' (LinearMap.ker π : Set V)))
    (hunit : D.unit ∈ annihilatorSubmodule hCD.pairing (LinearMap.ker π : Set V))
    [CompleteSpace (OrderUnitSpace (OperatorSystem.quotient hCD.symm π hπ hK_closed hunit))] :
    let Q := OperatorSystem.quotient hCD.symm π hπ hK_closed hunit
    let B_X := inducedQuotientPairing hCD.pairing.flip π hπ
    IsCompact (X := WeakBilin B_X.flip)
      ((toWeakBilin B_X.flip) '' {x : X | Q.orderUnitNorm x ≤ 1}) := by
  have : CompleteSpace (OrderUnitSpace C) :=
    OrderUnitSpace.completeSpace_of_isCompact_orderUnitBall hCD hcomp
  let Q := OperatorSystem.quotient hCD.symm π hπ hK_closed hunit
  let dQ := operatorSystemDuality_quotient hCD.symm π hπ hK_closed hunit
  let U := annihilatorSubmodule hCD.symm.pairing.flip (LinearMap.ker π : Set V)
  let B_X := inducedQuotientPairing hCD.symm.pairing π hπ
  have hπ_pos : C.IsMPositive Q 1 π := by
    rintro _ ⟨a, ha, rfl⟩
    rw [(dQ.levelwise_conic 1).1]
    intro u hu
    change 0 ≤ matrixDualPairing B_X 1 u (ampMap 1 π a)
    have hpair_a : ∀ (z : HerSpace 1 V) (w : HerSpace 1 U),
        matrixDualPairing B_X 1 w (ampMap 1 π z) =
          matrixDualPairing hCD.pairing 1 z (ampMap 1 U.subtype w) := by
      intro z w
      induction z using TensorProduct.inductionOn with
      | tmul A v =>
        induction w using TensorProduct.inductionOn with
        | tmul B u' =>
          simp only [ampMap_tmul, Submodule.coe_subtype, matrixDualPairing_tmul]
          rw [herTracePairing_symm 1 B A]
          congr 1
          exact inducedQuotientPairing_apply_map hCD.symm.pairing π hπ u' v
        | add w₁ w₂ hw₁ hw₂ =>
          rw [map_add, LinearMap.add_apply, map_add, map_add, hw₁, hw₂]
      | add z₁ z₂ hz₁ hz₂ =>
        rw [map_add, map_add, map_add, LinearMap.add_apply, hz₁, hz₂]
    rw [hpair_a a u]
    have hu_D : ampMap 1 U.subtype u ∈ D.cone 1 := hu
    rw [(hCD.levelwise_conic 1).1] at hu_D
    exact hu_D ha
  let q : OrderUnitSpace C →L[ℝ] OrderUnitSpace Q :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ OrderUnitSpace.equiv Q (π ((OrderUnitSpace.equiv C).symm v))
        map_add' := fun v₁ v₂ ↦ by simp [map_add]
        map_smul' := fun r v ↦ by simp [map_smul] }
      1 (fun v ↦ by
        rw [one_mul, OrderUnitSpace.norm_def, OrderUnitSpace.norm_def]
        exact OperatorSystem.orderUnitNorm_map_le (C₁ := C) (C₂ := Q) rfl hπ_pos _)
  have hq_apply : ∀ w : OrderUnitSpace C,
      q w = OrderUnitSpace.equiv Q (π ((OrderUnitSpace.equiv C).symm w)) := fun _ ↦ rfl
  have hq_surj : Function.Surjective q := fun x ↦ by
    obtain ⟨v, hv⟩ := hπ ((OrderUnitSpace.equiv Q).symm x)
    exact ⟨OrderUnitSpace.equiv C v, by
      rw [hq_apply, LinearEquiv.symm_apply_apply, hv, LinearEquiv.apply_symm_apply]⟩
  obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp
    (q.isOpenMap hq_surj (Metric.ball 0 1) Metric.isOpen_ball) (q 0)
    ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩
  rw [map_zero] at hδball
  let c : ℝ := 2 / δ
  have hcpos : 0 < c := div_pos two_pos hδpos
  have hsub_ball : {x : X | Q.orderUnitNorm x ≤ 1} ⊆
      π '' {v : V | C.orderUnitNorm v ≤ c} := by
    intro x hx
    let y : OrderUnitSpace Q := (δ / 2) • OrderUnitSpace.equiv Q x
    have hy_ball : y ∈ Metric.ball (0 : OrderUnitSpace Q) δ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hδpos),
        OrderUnitSpace.norm_def, LinearEquiv.symm_apply_apply]
      calc (δ / 2) * Q.orderUnitNorm x ≤ (δ / 2) * 1 :=
            mul_le_mul_of_nonneg_left hx (half_pos hδpos).le
        _ < δ := by linarith
    obtain ⟨v₀, hv₀_ball, hqv₀⟩ := hδball hy_ball
    rw [mem_ball_zero_iff, OrderUnitSpace.norm_def] at hv₀_ball
    refine ⟨c • (OrderUnitSpace.equiv C).symm v₀, ?_, ?_⟩
    · change C.orderUnitNorm (c • (OrderUnitSpace.equiv C).symm v₀) ≤ c
      rw [C.orderUnitNorm_smul, abs_of_pos hcpos]
      exact mul_le_of_le_one_right hcpos.le hv₀_ball.le
    · have h1 : π ((OrderUnitSpace.equiv C).symm v₀) = (δ / 2) • x := by
        simpa [hq_apply, y] using congrArg (OrderUnitSpace.equiv Q).symm hqv₀
      rw [map_smul, h1, smul_smul, show c * (δ / 2) = 1 by dsimp [c]; field_simp [hδpos.ne'],
        one_smul]
  have hq_weak_cont : Continuous (toWeakBilin B_X.flip ∘ π ∘ (toWeakBilin hCD.pairing).symm) := by
    refine WeakBilin.continuous_of_continuous_eval B_X.flip fun u ↦ ?_
    have heq : (fun v : WeakBilin hCD.pairing ↦
        B_X.flip ((toWeakBilin B_X.flip ∘ π ∘ (toWeakBilin hCD.pairing).symm) v) u) =
        fun v : WeakBilin hCD.pairing ↦ hCD.pairing ((toWeakBilin hCD.pairing).symm v) u.1 :=
      funext fun v ↦ inducedQuotientPairing_apply_map hCD.pairing.flip π hπ u
        ((toWeakBilin hCD.pairing).symm v)
    rw [heq]
    exact WeakBilin.eval_continuous hCD.pairing u.1
  have hcB_comp : IsCompact (X := WeakBilin hCD.pairing)
      ((toWeakBilin hCD.pairing) '' {v : V | C.orderUnitNorm v ≤ c}) := by
    have himg : ((toWeakBilin hCD.pairing) '' {v : V | C.orderUnitNorm v ≤ c}) =
        (fun z : WeakBilin hCD.pairing ↦ c • z) ''
          ((toWeakBilin hCD.pairing) '' {v : V | C.orderUnitNorm v ≤ 1}) := by
      ext z; simp only [mem_image, mem_ofPred_eq]; refine ⟨?_, ?_⟩
      · rintro ⟨v, hv, rfl⟩
        refine ⟨toWeakBilin hCD.pairing (c⁻¹ • v), ⟨c⁻¹ • v, ?_, rfl⟩, ?_⟩
        · rw [C.orderUnitNorm_smul, abs_of_pos (inv_pos.mpr hcpos), inv_mul_le_iff₀ hcpos, mul_one]
          exact hv
        · rw [← map_smul, smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        refine ⟨c • v, ?_, rfl⟩
        rw [C.orderUnitNorm_smul, abs_of_pos hcpos]
        exact mul_le_of_le_one_right hcpos.le hv
    rw [himg]; exact hcomp.image (continuous_const_smul c)
  have h_sup_comp : IsCompact (X := WeakBilin B_X.flip)
      ((toWeakBilin B_X.flip) '' (π '' {v : V | C.orderUnitNorm v ≤ c})) := by
    have himg : ((toWeakBilin B_X.flip) '' (π '' {v : V | C.orderUnitNorm v ≤ c})) =
        (toWeakBilin B_X.flip ∘ π ∘ (toWeakBilin hCD.pairing).symm) ''
          ((toWeakBilin hCD.pairing) '' {v : V | C.orderUnitNorm v ≤ c}) := by
      ext z; simp only [mem_image, Function.comp_apply]
      exact ⟨by rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨toWeakBilin hCD.pairing v, ⟨v, hv, rfl⟩, rfl⟩,
        by rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨π v, ⟨v, hv, rfl⟩, rfl⟩⟩
    rw [himg]; exact hcB_comp.image hq_weak_cont
  exact h_sup_comp.of_isClosed_subset (isClosed_orderUnitBall dQ.symm) (image_mono hsub_ball)

/-- **Proposition 4.8 (ultraweak realization corollary, `duality.tex` lines 1208–1209)**: under the
hypotheses of `isCompact_operatorSystemQuotient_orderUnitBall`, the Theorem 3.4 quotient operator
system `Q = OperatorSystem.quotient hCD.symm π hπ hK_closed hunit` on `X` admits an ultraweakly
closed unital complete order embedding into `B(H)`. -/
theorem exists_ultraweak_closed_realization_operatorSystemQuotient
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    {C : OperatorSystem V} {D : OperatorSystem W}
    (hCD : OperatorSystemDuality C D)
    (hcomp : IsCompact (X := WeakBilin hCD.pairing)
      ((toWeakBilin hCD.pairing) '' {v : V | C.orderUnitNorm v ≤ 1}))
    (π : V →ₗ[ℝ] X) (hπ : Function.Surjective π)
    (hK_closed : IsClosed (X := WeakBilin hCD.pairing)
      ((toWeakBilin hCD.pairing) '' (LinearMap.ker π : Set V)))
    (hunit : D.unit ∈ annihilatorSubmodule hCD.pairing (LinearMap.ker π : Set V))
    [CompleteSpace (OrderUnitSpace (OperatorSystem.quotient hCD.symm π hπ hK_closed hunit))] :
    let Q := OperatorSystem.quotient hCD.symm π hπ hK_closed hunit
    ∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (ρ : X →ₗ[ℝ] selfAdjoint (H →L[ℂ] H)),
      Q.IsUnital (boundedOperatorsOpSys H) ρ ∧
      Q.IsCompleteOrderEmbedding (boundedOperatorsOpSys H) ρ ∧
      IsClosed (X := TauCeti.ContinuousLinearMapUltraweak ℂ H H)
        ((fun T : selfAdjoint (H →L[ℂ] H) ↦
            TauCeti.ContinuousLinearMapUltraweak.ofCLM (T : H →L[ℂ] H)) ''
          (Set.range ρ)) :=
  exists_ultraweak_closed_realization
    (operatorSystemDuality_quotient hCD.symm π hπ hK_closed hunit).symm
    (isCompact_operatorSystemQuotient_orderUnitBall hCD hcomp π hπ hK_closed hunit)

end QuotientCompactness

end Papers.arxiv_2608_16395
