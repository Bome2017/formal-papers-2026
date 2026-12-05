module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ala' Alalabi, Lorena Bociu, Birgit Jacob
   and Kirsten Morris, "On Solvability of Irregular Infinite-Dimensional Differential-Algebraic
   Equations", arXiv:2611.12721 (v1), https://arxiv.org/abs/2611.12721v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12721.Defs
public import Papers.arxiv_2611_12721.IrregularWellposedness

public import Papers.arxiv_2611_12721.GraphRadiality
import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Analysis.Semigroups.GrowthBound
import TauCeti.Analysis.Semigroups.Resolvent.Complex
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Semigroup Generation and $E$-Radiality on Constrained Dynamic Subspaces

This module formalizes Section 4 of `arXiv:2611.12721v1`:
1. Theorem 5 (`\label{thm-constrained}`, `constrained_subspace_semigroup`): contraction semigroup
   generation on the constrained dynamic subspace `X₀ = cl(W₀)` without block structure.
2. Theorem 6 (`\label{thm-constrained-radial}`, `constrained_subspace_eRadial`): `E`-radiality of
   `A_c` on `(X_c, Z_c)` under bounded algebraic reconstruction on `X₀`.

## Source correspondence

* `Manuscript.tex` (`arXiv:2611.12721v1`), lines 983--1147.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2611_12721


/-! ### Theorem 5: Contraction semigroup on constrained dynamic subspace -/

section Theorem5

variable {X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]

/-- The constrained dynamic subspace `X₀ := cl(W₀) ⊆ X₁`. -/
def constrainedDynSubspace (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive) :
    Submodule ℂ (DynSpace E Q hEclosed hEQ) :=
  (reducedDom E Q A hEclosed hEQ).topologicalClosure

theorem constrainedDynSubspace_def (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive) :
    constrainedDynSubspace E Q A hEclosed hEQ =
      (reducedDom E Q A hEclosed hEQ).topologicalClosure := by
  rfl

theorem isClosed_constrainedDynSubspace (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive) :
    IsClosed (constrainedDynSubspace E Q A hEclosed hEQ : Set (DynSpace E Q hEclosed hEQ)) :=
  Submodule.isClosed_topologicalClosure _

/-- Helper mapping `x ∈ D` to `Ẽ⁻¹ Q* A Q x ∈ DynSpace`. -/
def tildeInvQAdjA (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (x : X) (hxD : x ∈ constrainedDom E Q A) : DynSpace E Q hEclosed hEQ :=
  let hx := (mem_constrainedDom_iff E Q A x).mp hxD
  EnergySpace.toUnderlying.symm
    ((tildeEInv E Q hEclosed hEQ).symm ⟨(Q : X →L[ℂ] Z).adjoint (A ⟨Q x, hx.1⟩), hx.2⟩)

private lemma tildeE_tildeInvQAdjA (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (x : X) (hxD : x ∈ constrainedDom E Q A) :
    tildeE E Q (tildeInvQAdjA E Q A hEclosed hEQ x hxD).val =
      ⟨(Q : X →L[ℂ] Z).adjoint (A ⟨Q x, ((mem_constrainedDom_iff E Q A x).mp hxD).1⟩),
        ((mem_constrainedDom_iff E Q A x).mp hxD).2⟩ := by
  dsimp only [tildeInvQAdjA]
  rw [EnergySpace.toUnderlying_symm_val, ← tildeEInv_apply E Q hEclosed hEQ,
    (tildeEInv E Q hEclosed hEQ).apply_symm_apply]

private lemma tildeInvQAdjA_zero (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (h0 : (0 : X) ∈ constrainedDom E Q A) :
    tildeInvQAdjA E Q A hEclosed hEQ 0 h0 = 0 := by
  apply EnergySpace.ext
  apply (tildeE_bijective E Q hEclosed hEQ).1
  rw [tildeE_tildeInvQAdjA]
  apply Subtype.ext
  have hdom0 : (⟨Q 0, ((mem_constrainedDom_iff E Q A 0).mp h0).1⟩ : A.domain) = 0 := by
    apply Subtype.ext; exact map_zero Q
  change (Q : X →L[ℂ] Z).adjoint (A ⟨Q 0, _⟩) =
    (tildeE E Q (0 : DynSpace E Q hEclosed hEQ).val : X)
  rw [congrArg A hdom0, A.map_zero, map_zero, EnergySpace.val_zero, map_zero, Submodule.coe_zero]

private lemma tildeInvQAdjA_add (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    {x y : X} (hx : x ∈ constrainedDom E Q A) (hy : y ∈ constrainedDom E Q A) :
    tildeInvQAdjA E Q A hEclosed hEQ (x + y) ((constrainedDom E Q A).add_mem hx hy) =
      tildeInvQAdjA E Q A hEclosed hEQ x hx + tildeInvQAdjA E Q A hEclosed hEQ y hy := by
  apply EnergySpace.ext
  apply (tildeE_bijective E Q hEclosed hEQ).1
  rw [tildeE_tildeInvQAdjA, EnergySpace.val_add, (tildeE E Q).map_add,
    tildeE_tildeInvQAdjA, tildeE_tildeInvQAdjA]
  apply Subtype.ext
  have hdom :
      (⟨Q (x + y), ((mem_constrainedDom_iff E Q A (x + y)).mp
          ((constrainedDom E Q A).add_mem hx hy)).1⟩ : A.domain) =
        ⟨Q x, ((mem_constrainedDom_iff E Q A x).mp hx).1⟩ +
        ⟨Q y, ((mem_constrainedDom_iff E Q A y).mp hy).1⟩ := by
    apply Subtype.ext; exact map_add Q x y
  change (Q : X →L[ℂ] Z).adjoint (A ⟨Q (x + y), _⟩) =
    (Q : X →L[ℂ] Z).adjoint (A ⟨Q x, _⟩) + (Q : X →L[ℂ] Z).adjoint (A ⟨Q y, _⟩)
  rw [congrArg A hdom, A.map_add, map_add]

private lemma tildeInvQAdjA_sub (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    {x y : X} (hx : x ∈ constrainedDom E Q A) (hy : y ∈ constrainedDom E Q A) :
    tildeInvQAdjA E Q A hEclosed hEQ (x - y) ((constrainedDom E Q A).sub_mem hx hy) =
      tildeInvQAdjA E Q A hEclosed hEQ x hx - tildeInvQAdjA E Q A hEclosed hEQ y hy := by
  apply EnergySpace.ext
  apply (tildeE_bijective E Q hEclosed hEQ).1
  rw [tildeE_tildeInvQAdjA, EnergySpace.val_sub, (tildeE E Q).map_sub,
    tildeE_tildeInvQAdjA, tildeE_tildeInvQAdjA]
  apply Subtype.ext
  have hdom :
      (⟨Q (x - y), ((mem_constrainedDom_iff E Q A (x - y)).mp
          ((constrainedDom E Q A).sub_mem hx hy)).1⟩ : A.domain) =
        ⟨Q x, ((mem_constrainedDom_iff E Q A x).mp hx).1⟩ -
        ⟨Q y, ((mem_constrainedDom_iff E Q A y).mp hy).1⟩ := by
    apply Subtype.ext; exact map_sub Q x y
  change (Q : X →L[ℂ] Z).adjoint (A ⟨Q (x - y), _⟩) =
    (Q : X →L[ℂ] Z).adjoint (A ⟨Q x, _⟩) - (Q : X →L[ℂ] Z).adjoint (A ⟨Q y, _⟩)
  rw [congrArg A hdom, A.map_sub, map_sub]

private lemma tildeInvQAdjA_smul (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (c : ℂ) {x : X} (hx : x ∈ constrainedDom E Q A) :
    tildeInvQAdjA E Q A hEclosed hEQ (c • x) ((constrainedDom E Q A).smul_mem c hx) =
      c • tildeInvQAdjA E Q A hEclosed hEQ x hx := by
  apply EnergySpace.ext
  apply (tildeE_bijective E Q hEclosed hEQ).1
  rw [tildeE_tildeInvQAdjA, EnergySpace.val_smul, (tildeE E Q).map_smul, tildeE_tildeInvQAdjA]
  apply Subtype.ext
  have hdom :
      (⟨Q (c • x), ((mem_constrainedDom_iff E Q A (c • x)).mp
          ((constrainedDom E Q A).smul_mem c hx)).1⟩ : A.domain) =
        c • ⟨Q x, ((mem_constrainedDom_iff E Q A x).mp hx).1⟩ := by
    apply Subtype.ext; exact map_smul Q c x
  change (Q : X →L[ℂ] Z).adjoint (A ⟨Q (c • x), _⟩) =
    c • (Q : X →L[ℂ] Z).adjoint (A ⟨Q x, _⟩)
  rw [congrArg A hdom, A.map_smul, map_smul]

private lemma tildeInvQAdjA_congr (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    {x y : X} (hxy : x = y) (hx : x ∈ constrainedDom E Q A) (hy : y ∈ constrainedDom E Q A) :
    tildeInvQAdjA E Q A hEclosed hEQ x hx = tildeInvQAdjA E Q A hEclosed hEQ y hy := by
  subst hxy
  rfl

/-- Domain `D(A₀)` of the reduced operator on `X₀`. -/
def constrainedDynDom (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive) :
    Submodule ℂ (constrainedDynSubspace E Q A hEclosed hEQ) where
  carrier :=
    { x₁ : constrainedDynSubspace E Q A hEclosed hEQ |
      ∃ x₂ ∈ algSubspace E,
        ∃ hxD : ((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂ ∈ constrainedDom E Q A,
          tildeInvQAdjA E Q A hEclosed hEQ
            (((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂) hxD ∈
            constrainedDynSubspace E Q A hEclosed hEQ }
  zero_mem' := by
    have h0 : ((0 : DynSpace E Q hEclosed hEQ).val : X) + 0 ∈ constrainedDom E Q A := by
      simp only [EnergySpace.val_zero, Submodule.coe_zero, add_zero]
      exact (constrainedDom E Q A).zero_mem
    refine ⟨0, (algSubspace E).zero_mem, h0, ?_⟩
    have heq : tildeInvQAdjA E Q A hEclosed hEQ
        (((0 : DynSpace E Q hEclosed hEQ).val : X) + 0) h0 = 0 := by
      rw [tildeInvQAdjA_congr E Q A hEclosed hEQ (by simp) h0 (constrainedDom E Q A).zero_mem,
        tildeInvQAdjA_zero]
    change tildeInvQAdjA E Q A hEclosed hEQ _ h0 ∈ constrainedDynSubspace E Q A hEclosed hEQ
    rw [heq]
    exact (constrainedDynSubspace E Q A hEclosed hEQ).zero_mem
  add_mem' := by
    rintro x₁ y₁ ⟨x₂, hx₂, hxD, hxmem⟩ ⟨y₂, hy₂, hyD, hymem⟩
    have hsumD :
        ((x₁ + y₁ : DynSpace E Q hEclosed hEQ).val : X) + (x₂ + y₂) ∈
          constrainedDom E Q A := by
      have heq :
          ((x₁ + y₁ : DynSpace E Q hEclosed hEQ).val : X) + (x₂ + y₂) =
            (((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂) +
              (((y₁ : DynSpace E Q hEclosed hEQ).val : X) + y₂) := by
        simp only [EnergySpace.val_add, Submodule.coe_add]
        abel
      rw [heq]
      exact (constrainedDom E Q A).add_mem hxD hyD
    refine ⟨x₂ + y₂, (algSubspace E).add_mem hx₂ hy₂, hsumD, ?_⟩
    have hval :
        tildeInvQAdjA E Q A hEclosed hEQ
            ((((x₁ + y₁ : constrainedDynSubspace E Q A hEclosed hEQ) :
              DynSpace E Q hEclosed hEQ).val : X) + (x₂ + y₂)) hsumD =
          tildeInvQAdjA E Q A hEclosed hEQ
            (((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂) hxD +
          tildeInvQAdjA E Q A hEclosed hEQ
            (((y₁ : DynSpace E Q hEclosed hEQ).val : X) + y₂) hyD := by
      rw [tildeInvQAdjA_congr E Q A hEclosed hEQ
        (show ((((x₁ + y₁ : constrainedDynSubspace E Q A hEclosed hEQ) :
            DynSpace E Q hEclosed hEQ).val : X) + (x₂ + y₂)) =
            (((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂) +
              (((y₁ : DynSpace E Q hEclosed hEQ).val : X) + y₂) by
          simp only [Submodule.coe_add, EnergySpace.val_add]; abel)
        hsumD ((constrainedDom E Q A).add_mem hxD hyD)]
      exact tildeInvQAdjA_add E Q A hEclosed hEQ hxD hyD
    rw [hval]
    exact (constrainedDynSubspace E Q A hEclosed hEQ).add_mem hxmem hymem
  smul_mem' := by
    rintro c x₁ ⟨x₂, hx₂, hxD, hxmem⟩
    have hsmulD :
        ((c • x₁ : DynSpace E Q hEclosed hEQ).val : X) + c • x₂ ∈ constrainedDom E Q A := by
      have heq :
          ((c • x₁ : DynSpace E Q hEclosed hEQ).val : X) + c • x₂ =
            c • (((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂) := by
        simp only [SetLike.val_smul, EnergySpace.val_smul, smul_add]
      rw [heq]
      exact (constrainedDom E Q A).smul_mem c hxD
    refine ⟨c • x₂, (algSubspace E).smul_mem c hx₂, hsmulD, ?_⟩
    have hval :
        tildeInvQAdjA E Q A hEclosed hEQ
            ((((c • x₁ : constrainedDynSubspace E Q A hEclosed hEQ) :
              DynSpace E Q hEclosed hEQ).val : X) + c • x₂) hsmulD =
          c • tildeInvQAdjA E Q A hEclosed hEQ
            (((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂) hxD := by
      rw [tildeInvQAdjA_congr E Q A hEclosed hEQ
        (show ((((c • x₁ : constrainedDynSubspace E Q A hEclosed hEQ) :
            DynSpace E Q hEclosed hEQ).val : X) + c • x₂) =
            c • (((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂) by
          simp only [SetLike.val_smul, EnergySpace.val_smul, smul_add])
        hsmulD ((constrainedDom E Q A).smul_mem c hxD)]
      exact tildeInvQAdjA_smul E Q A hEclosed hEQ c hxD
    rw [hval]
    exact (constrainedDynSubspace E Q A hEclosed hEQ).smul_mem c hxmem

theorem mem_constrainedDynDom_iff (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (x₁ : constrainedDynSubspace E Q A hEclosed hEQ) :
    x₁ ∈ constrainedDynDom E Q A hEclosed hEQ ↔
      ∃ x₂ ∈ algSubspace E,
        ∃ hxD : ((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂ ∈ constrainedDom E Q A,
          tildeInvQAdjA E Q A hEclosed hEQ
            (((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂) hxD ∈
            constrainedDynSubspace E Q A hEclosed hEQ := by
  rfl

private lemma unique_constrainedDynOp_val (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (hker0 : { y₁ : constrainedDynSubspace E Q A hEclosed hEQ |
      ∃ x₂ ∈ algSubspace E, ∃ hx₂D : x₂ ∈ constrainedDom E Q A,
        (Q : X →L[ℂ] Z).adjoint (A ⟨Q x₂, ((mem_constrainedDom_iff E Q A x₂).mp hx₂D).1⟩) =
          (tildeE E Q (y₁ : DynSpace E Q hEclosed hEQ).val : X) } = {0})
    {x₁ : DynSpace E Q hEclosed hEQ} {x₂ x₂' : X}
    (hx₂ : x₂ ∈ algSubspace E) (hx₂' : x₂' ∈ algSubspace E)
    (hD : (x₁.val : X) + x₂ ∈ constrainedDom E Q A)
    (hD' : (x₁.val : X) + x₂' ∈ constrainedDom E Q A)
    (hmem : tildeInvQAdjA E Q A hEclosed hEQ ((x₁.val : X) + x₂) hD ∈
      constrainedDynSubspace E Q A hEclosed hEQ)
    (hmem' : tildeInvQAdjA E Q A hEclosed hEQ ((x₁.val : X) + x₂') hD' ∈
      constrainedDynSubspace E Q A hEclosed hEQ) :
    tildeInvQAdjA E Q A hEclosed hEQ ((x₁.val : X) + x₂) hD =
      tildeInvQAdjA E Q A hEclosed hEQ ((x₁.val : X) + x₂') hD' := by
  let z₂ : X := x₂ - x₂'
  have hz₂alg : z₂ ∈ algSubspace E := (algSubspace E).sub_mem hx₂ hx₂'
  have hz₂D : z₂ ∈ constrainedDom E Q A := by
    have heq : z₂ = ((x₁.val : X) + x₂) - ((x₁.val : X) + x₂') := by dsimp only [z₂]; abel
    rw [heq]
    exact (constrainedDom E Q A).sub_mem hD hD'
  let y₁dyn : DynSpace E Q hEclosed hEQ := tildeInvQAdjA E Q A hEclosed hEQ z₂ hz₂D
  have hy₁_eq :
      y₁dyn =
        tildeInvQAdjA E Q A hEclosed hEQ ((x₁.val : X) + x₂) hD -
          tildeInvQAdjA E Q A hEclosed hEQ ((x₁.val : X) + x₂') hD' := by
    dsimp only [y₁dyn]
    rw [tildeInvQAdjA_congr E Q A hEclosed hEQ
      (show z₂ = ((x₁.val : X) + x₂) - ((x₁.val : X) + x₂') by dsimp only [z₂]; abel)
      hz₂D ((constrainedDom E Q A).sub_mem hD hD')]
    exact tildeInvQAdjA_sub E Q A hEclosed hEQ hD hD'
  have hy₁mem : y₁dyn ∈ constrainedDynSubspace E Q A hEclosed hEQ := by
    rw [hy₁_eq]
    exact (constrainedDynSubspace E Q A hEclosed hEQ).sub_mem hmem hmem'
  have hy₁in : (⟨y₁dyn, hy₁mem⟩ : constrainedDynSubspace E Q A hEclosed hEQ) ∈
      { y₁ : constrainedDynSubspace E Q A hEclosed hEQ |
        ∃ x₂ ∈ algSubspace E, ∃ hx₂D : x₂ ∈ constrainedDom E Q A,
          (Q : X →L[ℂ] Z).adjoint (A ⟨Q x₂, ((mem_constrainedDom_iff E Q A x₂).mp hx₂D).1⟩) =
            (tildeE E Q (y₁ : DynSpace E Q hEclosed hEQ).val : X) } := by
    refine ⟨z₂, hz₂alg, hz₂D, ?_⟩
    exact (congrArg Subtype.val (tildeE_tildeInvQAdjA E Q A hEclosed hEQ z₂ hz₂D)).symm
  rw [hker0, Set.mem_singleton_iff] at hy₁in
  have hy₁0 : y₁dyn = 0 := congrArg Subtype.val hy₁in
  rw [hy₁0] at hy₁_eq
  exact sub_eq_zero.mp hy₁_eq.symm

private noncomputable def constrainedDynFun (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (x₁ : constrainedDynDom E Q A hEclosed hEQ) :
    constrainedDynSubspace E Q A hEclosed hEQ :=
  let hx₂ := Classical.choose_spec x₁.2
  ⟨tildeInvQAdjA E Q A hEclosed hEQ
    (((x₁ : DynSpace E Q hEclosed hEQ).val : X) + Classical.choose x₁.2) hx₂.2.choose,
    hx₂.2.choose_spec⟩

private lemma constrainedDynFun_eq (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (hker0 : { y₁ : constrainedDynSubspace E Q A hEclosed hEQ |
      ∃ x₂ ∈ algSubspace E, ∃ hx₂D : x₂ ∈ constrainedDom E Q A,
        (Q : X →L[ℂ] Z).adjoint (A ⟨Q x₂, ((mem_constrainedDom_iff E Q A x₂).mp hx₂D).1⟩) =
          (tildeE E Q (y₁ : DynSpace E Q hEclosed hEQ).val : X) } = {0})
    (x₁ : constrainedDynDom E Q A hEclosed hEQ)
    {x₂ : X} (hx₂ : x₂ ∈ algSubspace E)
    (hxD : ((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂ ∈ constrainedDom E Q A)
    (hxmem : tildeInvQAdjA E Q A hEclosed hEQ
        (((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂) hxD ∈
      constrainedDynSubspace E Q A hEclosed hEQ) :
    (constrainedDynFun E Q A hEclosed hEQ x₁ : DynSpace E Q hEclosed hEQ) =
      tildeInvQAdjA E Q A hEclosed hEQ (((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂) hxD := by
  have hx := Classical.choose_spec x₁.2
  exact unique_constrainedDynOp_val E Q A hEclosed hEQ hker0
    hx.1 hx₂ hx.2.choose hxD hx.2.choose_spec hxmem

private lemma constrainedDynFun_add (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (hker0 : { y₁ : constrainedDynSubspace E Q A hEclosed hEQ |
      ∃ x₂ ∈ algSubspace E, ∃ hx₂D : x₂ ∈ constrainedDom E Q A,
        (Q : X →L[ℂ] Z).adjoint (A ⟨Q x₂, ((mem_constrainedDom_iff E Q A x₂).mp hx₂D).1⟩) =
          (tildeE E Q (y₁ : DynSpace E Q hEclosed hEQ).val : X) } = {0})
    (x₁ y₁ : constrainedDynDom E Q A hEclosed hEQ) :
    constrainedDynFun E Q A hEclosed hEQ (x₁ + y₁) =
      constrainedDynFun E Q A hEclosed hEQ x₁ + constrainedDynFun E Q A hEclosed hEQ y₁ := by
  apply Subtype.ext
  have hx := Classical.choose_spec x₁.2
  have hy := Classical.choose_spec y₁.2
  let sx := Classical.choose x₁.2
  let sy := Classical.choose y₁.2
  have hsumD :
      (((x₁ + y₁ : constrainedDynDom E Q A hEclosed hEQ) :
          DynSpace E Q hEclosed hEQ).val : X) + (sx + sy) ∈ constrainedDom E Q A := by
    have heq :
        (((x₁ + y₁ : constrainedDynDom E Q A hEclosed hEQ) :
            DynSpace E Q hEclosed hEQ).val : X) + (sx + sy) =
          (((x₁ : DynSpace E Q hEclosed hEQ).val : X) + sx) +
            (((y₁ : DynSpace E Q hEclosed hEQ).val : X) + sy) := by
      simp only [Submodule.coe_add, EnergySpace.val_add]; abel
    rw [heq]
    exact (constrainedDom E Q A).add_mem hx.2.choose hy.2.choose
  have hsum_eq :
      tildeInvQAdjA E Q A hEclosed hEQ
          ((((x₁ + y₁ : constrainedDynDom E Q A hEclosed hEQ) :
              DynSpace E Q hEclosed hEQ).val : X) + (sx + sy)) hsumD =
        (constrainedDynFun E Q A hEclosed hEQ x₁ : DynSpace E Q hEclosed hEQ) +
          (constrainedDynFun E Q A hEclosed hEQ y₁ : DynSpace E Q hEclosed hEQ) := by
    rw [tildeInvQAdjA_congr E Q A hEclosed hEQ
      (show ((((x₁ + y₁ : constrainedDynDom E Q A hEclosed hEQ) :
            DynSpace E Q hEclosed hEQ).val : X) + (sx + sy)) =
          (((x₁ : DynSpace E Q hEclosed hEQ).val : X) + sx) +
            (((y₁ : DynSpace E Q hEclosed hEQ).val : X) + sy) by
        simp only [Submodule.coe_add, EnergySpace.val_add]; abel)
      hsumD ((constrainedDom E Q A).add_mem hx.2.choose hy.2.choose)]
    exact tildeInvQAdjA_add E Q A hEclosed hEQ hx.2.choose hy.2.choose
  have hsumMem :
      tildeInvQAdjA E Q A hEclosed hEQ
          ((((x₁ + y₁ : constrainedDynDom E Q A hEclosed hEQ) :
              DynSpace E Q hEclosed hEQ).val : X) + (sx + sy)) hsumD ∈
        constrainedDynSubspace E Q A hEclosed hEQ := by
    rw [hsum_eq]
    exact (constrainedDynSubspace E Q A hEclosed hEQ).add_mem
      (constrainedDynFun E Q A hEclosed hEQ x₁).2
      (constrainedDynFun E Q A hEclosed hEQ y₁).2
  rw [constrainedDynFun_eq E Q A hEclosed hEQ hker0 (x₁ + y₁)
    ((algSubspace E).add_mem hx.1 hy.1) hsumD hsumMem]
  exact hsum_eq

private lemma constrainedDynFun_smul (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (hker0 : { y₁ : constrainedDynSubspace E Q A hEclosed hEQ |
      ∃ x₂ ∈ algSubspace E, ∃ hx₂D : x₂ ∈ constrainedDom E Q A,
        (Q : X →L[ℂ] Z).adjoint (A ⟨Q x₂, ((mem_constrainedDom_iff E Q A x₂).mp hx₂D).1⟩) =
          (tildeE E Q (y₁ : DynSpace E Q hEclosed hEQ).val : X) } = {0})
    (c : ℂ) (x₁ : constrainedDynDom E Q A hEclosed hEQ) :
    constrainedDynFun E Q A hEclosed hEQ (c • x₁) =
      c • constrainedDynFun E Q A hEclosed hEQ x₁ := by
  apply Subtype.ext
  have hx := Classical.choose_spec x₁.2
  let sx := Classical.choose x₁.2
  have hsmulD :
      (((c • x₁ : constrainedDynDom E Q A hEclosed hEQ) :
          DynSpace E Q hEclosed hEQ).val : X) + c • sx ∈ constrainedDom E Q A := by
    have heq :
        (((c • x₁ : constrainedDynDom E Q A hEclosed hEQ) :
            DynSpace E Q hEclosed hEQ).val : X) + c • sx =
          c • (((x₁ : DynSpace E Q hEclosed hEQ).val : X) + sx) := by
      simp only [SetLike.val_smul, EnergySpace.val_smul, smul_add]
    rw [heq]
    exact (constrainedDom E Q A).smul_mem c hx.2.choose
  have hsmul_eq :
      tildeInvQAdjA E Q A hEclosed hEQ
          ((((c • x₁ : constrainedDynDom E Q A hEclosed hEQ) :
              DynSpace E Q hEclosed hEQ).val : X) + c • sx) hsmulD =
        c • (constrainedDynFun E Q A hEclosed hEQ x₁ : DynSpace E Q hEclosed hEQ) := by
    rw [tildeInvQAdjA_congr E Q A hEclosed hEQ
      (show ((((c • x₁ : constrainedDynDom E Q A hEclosed hEQ) :
            DynSpace E Q hEclosed hEQ).val : X) + c • sx) =
          c • (((x₁ : DynSpace E Q hEclosed hEQ).val : X) + sx) by
        simp only [SetLike.val_smul, EnergySpace.val_smul, smul_add])
      hsmulD ((constrainedDom E Q A).smul_mem c hx.2.choose)]
    exact tildeInvQAdjA_smul E Q A hEclosed hEQ c hx.2.choose
  have hsmulMem :
      tildeInvQAdjA E Q A hEclosed hEQ
          ((((c • x₁ : constrainedDynDom E Q A hEclosed hEQ) :
              DynSpace E Q hEclosed hEQ).val : X) + c • sx) hsmulD ∈
        constrainedDynSubspace E Q A hEclosed hEQ := by
    rw [hsmul_eq]
    exact (constrainedDynSubspace E Q A hEclosed hEQ).smul_mem c
      (constrainedDynFun E Q A hEclosed hEQ x₁).2
  rw [constrainedDynFun_eq E Q A hEclosed hEQ hker0 (c • x₁)
    ((algSubspace E).smul_mem c hx.1) hsmulD hsmulMem]
  exact hsmul_eq

/-- The reduced operator `A₀ : D(A₀) ⊂ X₀ → X₀` on `X₀`. -/
noncomputable def constrainedDynOp (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (hker0 : { y₁ : constrainedDynSubspace E Q A hEclosed hEQ |
      ∃ x₂ ∈ algSubspace E, ∃ hx₂D : x₂ ∈ constrainedDom E Q A,
        (Q : X →L[ℂ] Z).adjoint (A ⟨Q x₂, ((mem_constrainedDom_iff E Q A x₂).mp hx₂D).1⟩) =
          (tildeE E Q (y₁ : DynSpace E Q hEclosed hEQ).val : X) } = {0}) :
    constrainedDynSubspace E Q A hEclosed hEQ →ₗ.[ℂ]
      constrainedDynSubspace E Q A hEclosed hEQ where
  domain := constrainedDynDom E Q A hEclosed hEQ
  toFun :=
    { toFun := constrainedDynFun E Q A hEclosed hEQ
      map_add' := constrainedDynFun_add E Q A hEclosed hEQ hker0
      map_smul' := constrainedDynFun_smul E Q A hEclosed hEQ hker0 }

@[simp]
theorem constrainedDynOp_domain (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (hker0 : { y₁ : constrainedDynSubspace E Q A hEclosed hEQ |
      ∃ x₂ ∈ algSubspace E, ∃ hx₂D : x₂ ∈ constrainedDom E Q A,
        (Q : X →L[ℂ] Z).adjoint (A ⟨Q x₂, ((mem_constrainedDom_iff E Q A x₂).mp hx₂D).1⟩) =
          (tildeE E Q (y₁ : DynSpace E Q hEclosed hEQ).val : X) } = {0}) :
    (constrainedDynOp E Q A hEclosed hEQ hker0).domain =
      constrainedDynDom E Q A hEclosed hEQ := by
  rfl

theorem constrainedDynOp_apply_eq (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (hker0 : { y₁ : constrainedDynSubspace E Q A hEclosed hEQ |
      ∃ x₂ ∈ algSubspace E, ∃ hx₂D : x₂ ∈ constrainedDom E Q A,
        (Q : X →L[ℂ] Z).adjoint (A ⟨Q x₂, ((mem_constrainedDom_iff E Q A x₂).mp hx₂D).1⟩) =
          (tildeE E Q (y₁ : DynSpace E Q hEclosed hEQ).val : X) } = {0})
    (x₁ : (constrainedDynOp E Q A hEclosed hEQ hker0).domain)
    {x₂ : X} (hx₂ : x₂ ∈ algSubspace E)
    (hxD : ((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂ ∈ constrainedDom E Q A)
    (hxmem : tildeInvQAdjA E Q A hEclosed hEQ
        (((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂) hxD ∈
      constrainedDynSubspace E Q A hEclosed hEQ) :
    tildeE E Q ((constrainedDynOp E Q A hEclosed hEQ hker0 x₁ :
        constrainedDynSubspace E Q A hEclosed hEQ) : DynSpace E Q hEclosed hEQ).val =
      ⟨(Q : X →L[ℂ] Z).adjoint
        (A ⟨Q (((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂),
          ((mem_constrainedDom_iff E Q A _).mp hxD).1⟩),
        ((mem_constrainedDom_iff E Q A _).mp hxD).2⟩ := by
  change tildeE E Q (constrainedDynFun E Q A hEclosed hEQ x₁ : DynSpace E Q hEclosed hEQ).val = _
  rw [constrainedDynFun_eq E Q A hEclosed hEQ hker0 x₁ hx₂ hxD hxmem, tildeE_tildeInvQAdjA]

/-- **Theorem 5**: under closedness of `ran E`, positivity of `Q* E`,
dissipativity of `Q* A Q|_D`, `{ y₁ ∈ X₀ | ∃ x₂ ∈ X₂ ∩ D, Q* A Q x₂ = Ẽ y₁ } = {0}`, and
`E X₀ ⊆ ran(E - A Q)`, the reduced operator `A₀` generates a contraction semigroup on `X₀`. -/
theorem constrained_subspace_semigroup (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (hdiss : ∀ x : X, (hx : x ∈ constrainedDom E Q A) →
      (⟪(Q : X →L[ℂ] Z).adjoint (A ⟨Q x, ((mem_constrainedDom_iff E Q A x).mp hx).1⟩),
        x⟫_ℂ).re ≤ 0)
    (hker0 : { y₁ : constrainedDynSubspace E Q A hEclosed hEQ |
      ∃ x₂ ∈ algSubspace E, ∃ hx₂D : x₂ ∈ constrainedDom E Q A,
        (Q : X →L[ℂ] Z).adjoint (A ⟨Q x₂, ((mem_constrainedDom_iff E Q A x₂).mp hx₂D).1⟩) =
          (tildeE E Q (y₁ : DynSpace E Q hEclosed hEQ).val : X) } = {0})
    (hrange0 : ∀ y₁ : constrainedDynSubspace E Q A hEclosed hEQ,
      ∃ x : X, ∃ hx : Q x ∈ A.domain,
        E x - A ⟨Q x, hx⟩ = E ((y₁ : DynSpace E Q hEclosed hEQ).val : X)) :
    GeneratesContractionSemigroup (constrainedDynOp E Q A hEclosed hEQ hker0) := by
  have _ : CompleteSpace (dynSubspace E Q) :=
    (isClosed_dynSubspace E Q hEclosed).completeSpace_coe
  have _ : CompleteSpace (constrainedDynSubspace E Q A hEclosed hEQ) :=
    (isClosed_constrainedDynSubspace E Q A hEclosed hEQ).completeSpace_coe
  refine (hilbert_lumer_phillips (constrainedDynOp E Q A hEclosed hEQ hker0)).mpr ⟨?_, ?_⟩
  · intro x₁
    have hx₁D : (x₁ : constrainedDynSubspace E Q A hEclosed hEQ) ∈
        constrainedDynDom E Q A hEclosed hEQ :=
      constrainedDynOp_domain E Q A hEclosed hEQ hker0 ▸ x₁.2
    have hx := Classical.choose_spec hx₁D
    set x₂ := Classical.choose hx₁D
    have hEq := constrainedDynOp_apply_eq E Q A hEclosed hEQ hker0 x₁ hx.1 hx.2.choose
      hx.2.choose_spec
    have horth :
        ⟪(Q : X →L[ℂ] Z).adjoint
            (A ⟨Q (((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂),
              ((mem_constrainedDom_iff E Q A _).mp hx.2.choose).1⟩),
          x₂⟫_ℂ = 0 := by
      have hmem :
          (Q : X →L[ℂ] Z).adjoint
              (A ⟨Q (((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂),
                ((mem_constrainedDom_iff E Q A _).mp hx.2.choose).1⟩) ∈
            (algSubspace E)ᗮ := by
        rw [← dynSubspace_eq_algSubspace_orthogonal E Q hEclosed hEQ]
        exact ((mem_constrainedDom_iff E Q A _).mp hx.2.choose).2
      exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hmem x₂ hx.1)
    have hinner :
        ⟪constrainedDynOp E Q A hEclosed hEQ hker0 x₁,
          (x₁ : constrainedDynSubspace E Q A hEclosed hEQ)⟫_ℂ =
          ⟪(Q : X →L[ℂ] Z).adjoint
              (A ⟨Q (((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂),
                ((mem_constrainedDom_iff E Q A _).mp hx.2.choose).1⟩),
            ((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂⟫_ℂ := by
      calc ⟪((constrainedDynOp E Q A hEclosed hEQ hker0 x₁ :
            constrainedDynSubspace E Q A hEclosed hEQ) : DynSpace E Q hEclosed hEQ),
          (x₁ : DynSpace E Q hEclosed hEQ)⟫_ℂ
          = ⟪((constrainedDynOp E Q A hEclosed hEQ hker0 x₁ :
                constrainedDynSubspace E Q A hEclosed hEQ) :
                DynSpace E Q hEclosed hEQ).val,
              tildeE E Q (x₁ : DynSpace E Q hEclosed hEQ).val⟫_ℂ :=
            EnergySpace.inner_eq _ _
        _ = ⟪tildeE E Q ((constrainedDynOp E Q A hEclosed hEQ hker0 x₁ :
              constrainedDynSubspace E Q A hEclosed hEQ) : DynSpace E Q hEclosed hEQ).val,
            (x₁ : DynSpace E Q hEclosed hEQ).val⟫_ℂ :=
            ((tildeE_isPositive E Q hEQ).inner_left_eq_inner_right _ _).symm
        _ = ⟪(Q : X →L[ℂ] Z).adjoint
              (A ⟨Q (((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂),
                ((mem_constrainedDom_iff E Q A _).mp hx.2.choose).1⟩),
            ((x₁ : DynSpace E Q hEclosed hEQ).val : X)⟫_ℂ := by
            rw [hEq, Submodule.coe_inner]
        _ = ⟪(Q : X →L[ℂ] Z).adjoint
              (A ⟨Q (((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂),
                ((mem_constrainedDom_iff E Q A _).mp hx.2.choose).1⟩),
            ((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂⟫_ℂ := by
            rw [inner_add_right, horth, add_zero]
    rw [hinner]
    exact hdiss (((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂) hx.2.choose
  · intro y₁
    obtain ⟨x, hxDom, hEq⟩ := hrange0 y₁
    have hsup : x ∈ dynSubspace E Q ⊔ algSubspace E := by
      rw [dynSubspace_sup_algSubspace E Q hEclosed hEQ]
      exact Submodule.mem_top
    obtain ⟨x₁, hx₁, x₂, hx₂, hxsum⟩ := Submodule.mem_sup.mp hsup
    have hEx₂ : E x₂ = 0 := (mem_algSubspace_iff E x₂).mp hx₂
    have hEx : E x = E x₁ := by rw [← hxsum, map_add, hEx₂, add_zero]
    have hQAx :
        (Q : X →L[ℂ] Z).adjoint (A ⟨Q x, hxDom⟩) =
          (Q : X →L[ℂ] Z).adjoint (E (x₁ - ((y₁ : DynSpace E Q hEclosed hEQ).val : X))) := by
      have hsub : A ⟨Q x, hxDom⟩ = E x - E ((y₁ : DynSpace E Q hEclosed hEQ).val : X) := by
        rw [← hEq]; abel
      rw [hsub, hEx, ← map_sub, map_sub, map_sub]
    have hxDyn : (Q : X →L[ℂ] Z).adjoint (A ⟨Q x, hxDom⟩) ∈ dynSubspace E Q := by
      rw [hQAx]
      have hmem :
          (Q : X →L[ℂ] Z).adjoint (E (x₁ - ((y₁ : DynSpace E Q hEclosed hEQ).val : X))) ∈
            LinearMap.range ((Q : X →L[ℂ] Z).adjoint ∘L E : X →ₗ[ℂ] X) :=
        ⟨x₁ - ((y₁ : DynSpace E Q hEclosed hEQ).val : X), rfl⟩
      rwa [← dynSubspace_def] at hmem
    have hxDom' : Q (x₁ + x₂) ∈ A.domain := by rw [hxsum]; exact hxDom
    have hxD : x₁ + x₂ ∈ constrainedDom E Q A := by
      rw [mem_constrainedDom_iff]
      refine ⟨hxDom', ?_⟩
      have hdomEq : (⟨Q (x₁ + x₂), hxDom'⟩ : A.domain) = ⟨Q x, hxDom⟩ :=
        Subtype.ext (by dsimp only; rw [hxsum])
      rw [congrArg A hdomEq]
      exact hxDyn
    let x₁E : DynSpace E Q hEclosed hEQ := ⟨⟨x₁, hx₁⟩⟩
    have hx₁W₀ : x₁E ∈ reducedDom E Q A hEclosed hEQ :=
      (mem_reducedDom_iff E Q A hEclosed hEQ x₁E).mpr ⟨x₂, hx₂, hxD⟩
    have hx₁X₀ : x₁E ∈ constrainedDynSubspace E Q A hEclosed hEQ :=
      Submodule.le_topologicalClosure _ hx₁W₀
    have hinv_eq :
        tildeInvQAdjA E Q A hEclosed hEQ ((x₁E.val : X) + x₂) hxD =
          x₁E - (y₁ : DynSpace E Q hEclosed hEQ) := by
      apply EnergySpace.ext
      apply (tildeE_bijective E Q hEclosed hEQ).1
      rw [tildeE_tildeInvQAdjA, EnergySpace.val_sub, (tildeE E Q).map_sub]
      apply Subtype.ext
      rw [Submodule.coe_sub, coe_tildeE_apply, coe_tildeE_apply]
      have hdomEq :
          (⟨Q (x₁ + x₂), ((mem_constrainedDom_iff E Q A _).mp hxD).1⟩ : A.domain) =
            ⟨Q x, hxDom⟩ :=
        Subtype.ext (by dsimp only; rw [hxsum])
      change (Q : X →L[ℂ] Z).adjoint (A ⟨Q (x₁ + x₂), _⟩) =
        (Q : X →L[ℂ] Z).adjoint (E x₁) -
          (Q : X →L[ℂ] Z).adjoint (E ((y₁ : DynSpace E Q hEclosed hEQ).val : X))
      rw [congrArg A hdomEq, hQAx, map_sub, map_sub]
    have hx₁Dom :
        (⟨x₁E, hx₁X₀⟩ : constrainedDynSubspace E Q A hEclosed hEQ) ∈
          (constrainedDynOp E Q A hEclosed hEQ hker0).domain := by
      rw [constrainedDynOp_domain, mem_constrainedDynDom_iff]
      refine ⟨x₂, hx₂, hxD, ?_⟩
      change tildeInvQAdjA E Q A hEclosed hEQ ((x₁E.val : X) + x₂) hxD ∈
        constrainedDynSubspace E Q A hEclosed hEQ
      rw [hinv_eq]
      exact (constrainedDynSubspace E Q A hEclosed hEQ).sub_mem hx₁X₀ y₁.2
    refine ⟨⟨⟨x₁E, hx₁X₀⟩, hx₁Dom⟩, ?_⟩
    apply Subtype.ext
    change x₁E - ((constrainedDynOp E Q A hEclosed hEQ hker0 ⟨⟨x₁E, hx₁X₀⟩, hx₁Dom⟩ :
        constrainedDynSubspace E Q A hEclosed hEQ) : DynSpace E Q hEclosed hEQ) =
      (y₁ : DynSpace E Q hEclosed hEQ)
    apply EnergySpace.ext
    apply (tildeE_bijective E Q hEclosed hEQ).1
    rw [EnergySpace.val_sub, (tildeE E Q).map_sub,
      constrainedDynOp_apply_eq E Q A hEclosed hEQ hker0 ⟨⟨x₁E, hx₁X₀⟩, hx₁Dom⟩ hx₂ hxD
        (by
          change tildeInvQAdjA E Q A hEclosed hEQ ((x₁E.val : X) + x₂) hxD ∈
            constrainedDynSubspace E Q A hEclosed hEQ
          rw [hinv_eq]
          exact (constrainedDynSubspace E Q A hEclosed hEQ).sub_mem hx₁X₀ y₁.2)]
    apply Subtype.ext
    rw [Submodule.coe_sub, coe_tildeE_apply, coe_tildeE_apply]
    have hdomEq :
        (⟨Q (x₁ + x₂), ((mem_constrainedDom_iff E Q A _).mp hxD).1⟩ : A.domain) =
          ⟨Q x, hxDom⟩ :=
      Subtype.ext (by dsimp only; rw [hxsum])
    change (Q : X →L[ℂ] Z).adjoint (E x₁) -
        (Q : X →L[ℂ] Z).adjoint (A ⟨Q (x₁ + x₂), _⟩) =
      (Q : X →L[ℂ] Z).adjoint (E ((y₁ : DynSpace E Q hEclosed hEQ).val : X))
    rw [congrArg A hdomEq, hQAx, map_sub, map_sub]
    abel

end Theorem5

/-! ### Theorem 6: E-radiality on constrained dynamic subspaces -/

section Theorem6

variable {X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]

private def dynSubLiftCLM (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive) :
    constrainedDynSubspace E Q A hEclosed hEQ →L[ℂ] X :=
  (dynSubspace E Q).subtypeL.comp
    (EnergySpace.toUnderlying.toContinuousLinearMap.comp
      (constrainedDynSubspace E Q A hEclosed hEQ).subtypeL)

/-- Graph map `J : X₀ →L[ℂ] X` defined by `J x₁ = x₁ + A_a x₁`. -/
def constrainedGraphMap (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (A_a : constrainedDynSubspace E Q A hEclosed hEQ →L[ℂ] algSubspace E) :
    constrainedDynSubspace E Q A hEclosed hEQ →L[ℂ] X :=
  dynSubLiftCLM E Q A hEclosed hEQ + (algSubspace E).subtypeL.comp A_a

@[simp]
theorem constrainedGraphMap_apply (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (A_a : constrainedDynSubspace E Q A hEclosed hEQ →L[ℂ] algSubspace E)
    (x₁ : constrainedDynSubspace E Q A hEclosed hEQ) :
    constrainedGraphMap E Q A hEclosed hEQ A_a x₁ =
      ((x₁ : DynSpace E Q hEclosed hEQ).val : X) + (A_a x₁ : X) := by
  simp [constrainedGraphMap, dynSubLiftCLM, EnergySpace.toUnderlying_apply]

/-- State space `X_c := J(X₀) = { x₁ + A_a x₁ : x₁ ∈ X₀ }`. -/
def constrainedGraphSpace (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (A_a : constrainedDynSubspace E Q A hEclosed hEQ →L[ℂ] algSubspace E) : Submodule ℂ X :=
  LinearMap.range (constrainedGraphMap E Q A hEclosed hEQ A_a :
    constrainedDynSubspace E Q A hEclosed hEQ →ₗ[ℂ] X)

theorem mem_constrainedGraphSpace_iff (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (A_a : constrainedDynSubspace E Q A hEclosed hEQ →L[ℂ] algSubspace E) (x : X) :
    x ∈ constrainedGraphSpace E Q A hEclosed hEQ A_a ↔
      ∃ x₁ : constrainedDynSubspace E Q A hEclosed hEQ,
        ((x₁ : DynSpace E Q hEclosed hEQ).val : X) + (A_a x₁ : X) = x := by
  simp [constrainedGraphSpace, LinearMap.mem_range]

/-- Codomain space `Z_c := E(X₀)`. -/
def constrainedOutSpace (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive) : Submodule ℂ Z :=
  LinearMap.range ((E.comp (dynSubLiftCLM E Q A hEclosed hEQ) :
    constrainedDynSubspace E Q A hEclosed hEQ →ₗ[ℂ] Z))

theorem mem_constrainedOutSpace_iff (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive) (z : Z) :
    z ∈ constrainedOutSpace E Q A hEclosed hEQ ↔
      ∃ x₁ : constrainedDynSubspace E Q A hEclosed hEQ,
        E ((x₁ : DynSpace E Q hEclosed hEQ).val : X) = z := by
  simp [constrainedOutSpace, LinearMap.mem_range, dynSubLiftCLM, EnergySpace.toUnderlying_apply]

private def projToDyn (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive) :
    X →L[ℂ] DynSpace E Q hEclosed hEQ :=
  have _ : CompleteSpace (dynSubspace E Q) :=
    (isClosed_dynSubspace E Q hEclosed).completeSpace_coe
  EnergySpace.toUnderlying.symm.toContinuousLinearMap.comp
    (dynSubspace E Q).orthogonalProjectionOnto

private lemma projToDyn_add_alg (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (x₁ : DynSpace E Q hEclosed hEQ) {x₂ : X} (hx₂ : x₂ ∈ algSubspace E) :
    projToDyn E Q hEclosed hEQ ((x₁.val : X) + x₂) = x₁ := by
  have _ : CompleteSpace (dynSubspace E Q) :=
    (isClosed_dynSubspace E Q hEclosed).completeSpace_coe
  apply EnergySpace.ext
  have h1 : (dynSubspace E Q).orthogonalProjectionOnto (x₁.val : X) = x₁.val :=
    (dynSubspace E Q).orthogonalProjectionOnto_mem_subspace_eq_self x₁.val
  have h2 : (dynSubspace E Q).orthogonalProjectionOnto x₂ = 0 := by
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff,
      dynSubspace_eq_algSubspace_orthogonal E Q hEclosed hEQ]
    exact (Submodule.le_orthogonal_orthogonal (algSubspace E)) hx₂
  change (EnergySpace.toUnderlying.symm
    ((dynSubspace E Q).orthogonalProjectionOnto ((x₁.val : X) + x₂))).val = x₁.val
  rw [EnergySpace.toUnderlying_symm_val, map_add, h1, h2, add_zero]

private def leftInvE (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive) :
    Z →L[ℂ] DynSpace E Q hEclosed hEQ :=
  have _ : CompleteSpace (dynSubspace E Q) :=
    (isClosed_dynSubspace E Q hEclosed).completeSpace_coe
  EnergySpace.toUnderlying.symm.toContinuousLinearMap.comp
    ((tildeEInv E Q hEclosed hEQ).symm.toContinuousLinearMap.comp
      ((dynSubspace E Q).orthogonalProjectionOnto.comp (Q : X →L[ℂ] Z).adjoint))

private lemma leftInvE_apply_E (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (x₁ : DynSpace E Q hEclosed hEQ) :
    leftInvE E Q hEclosed hEQ (E (x₁.val : X)) = x₁ := by
  have _ : CompleteSpace (dynSubspace E Q) :=
    (isClosed_dynSubspace E Q hEclosed).completeSpace_coe
  apply EnergySpace.ext
  change (EnergySpace.toUnderlying.symm ((tildeEInv E Q hEclosed hEQ).symm
    ((dynSubspace E Q).orthogonalProjectionOnto ((Q : X →L[ℂ] Z).adjoint (E (x₁.val : X)))))).val =
    x₁.val
  rw [EnergySpace.toUnderlying_symm_val]
  have hmem : (Q : X →L[ℂ] Z).adjoint (E (x₁.val : X)) = (tildeE E Q x₁.val : X) :=
    (coe_tildeE_apply E Q x₁.val).symm
  rw [hmem, (dynSubspace E Q).orthogonalProjectionOnto_mem_subspace_eq_self (tildeE E Q x₁.val),
    ← tildeEInv_apply E Q hEclosed hEQ, (tildeEInv E Q hEclosed hEQ).symm_apply_apply]

theorem isClosed_constrainedGraphSpace (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (A_a : constrainedDynSubspace E Q A hEclosed hEQ →L[ℂ] algSubspace E) :
    IsClosed (constrainedGraphSpace E Q A hEclosed hEQ A_a : Set X) := by
  let P := projToDyn E Q hEclosed hEQ
  let X₀ := constrainedDynSubspace E Q A hEclosed hEQ
  let S₁ : Set X := P ⁻¹' (X₀ : Set (DynSpace E Q hEclosed hEQ))
  have hS₁ : IsClosed S₁ :=
    (isClosed_constrainedDynSubspace E Q A hEclosed hEQ).preimage P.continuous
  have hset :
      (constrainedGraphSpace E Q A hEclosed hEQ A_a : Set X) =
        Subtype.val ''
          { y : S₁ | (y : X) = ((P y.1).val : X) + (A_a ⟨P y.1, y.2⟩ : X) } := by
    ext x
    simp only [SetLike.mem_coe, mem_constrainedGraphSpace_iff, Set.mem_image, Subtype.exists,
      Set.mem_ofPred_eq, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨x₁, hx₁mem, rfl⟩
      have hPx : P ((x₁.val : X) + (A_a ⟨x₁, hx₁mem⟩ : X)) = x₁ :=
        projToDyn_add_alg E Q hEclosed hEQ x₁ (A_a ⟨x₁, hx₁mem⟩).2
      have hxS₁ : (x₁.val : X) + (A_a ⟨x₁, hx₁mem⟩ : X) ∈ S₁ := by
        change P _ ∈ (X₀ : Set (DynSpace E Q hEclosed hEQ))
        rw [hPx]
        exact hx₁mem
      refine ⟨hxS₁, ?_⟩
      have hx₁eq :
          (⟨P ((x₁.val : X) + (A_a ⟨x₁, hx₁mem⟩ : X)), hxS₁⟩ : X₀) = ⟨x₁, hx₁mem⟩ :=
        Subtype.ext hPx
      rw [hx₁eq, hPx]
    · rintro ⟨hxS₁, hxeq⟩
      exact ⟨P x, hxS₁, hxeq.symm⟩
  rw [hset]
  have hcl_sub :
      IsClosed { y : S₁ | (y : X) = ((P y.1).val : X) + (A_a ⟨P y.1, y.2⟩ : X) } := by
    refine isClosed_eq continuous_subtype_val ?_
    refine Continuous.add ?_ ?_
    · have hcont :
          Continuous (fun y : S₁ ↦ ((EnergySpace.toUnderlying (P y.1) : dynSubspace E Q) : X)) :=
        continuous_subtype_val.comp (EnergySpace.toUnderlying.continuous.comp
          (P.continuous.comp continuous_subtype_val))
      simpa only [EnergySpace.toUnderlying_apply] using hcont
    · refine continuous_subtype_val.comp (A_a.continuous.comp ?_)
      exact Continuous.subtype_mk (P.continuous.comp continuous_subtype_val) _
  exact hS₁.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hcl_sub

theorem isClosed_constrainedOutSpace (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive) :
    IsClosed (constrainedOutSpace E Q A hEclosed hEQ : Set Z) := by
  let L := leftInvE E Q hEclosed hEQ
  let X₀ := constrainedDynSubspace E Q A hEclosed hEQ
  let S₁ : Set Z := L ⁻¹' (X₀ : Set (DynSpace E Q hEclosed hEQ))
  have hS₁ : IsClosed S₁ :=
    (isClosed_constrainedDynSubspace E Q A hEclosed hEQ).preimage L.continuous
  have hset :
      (constrainedOutSpace E Q A hEclosed hEQ : Set Z) =
        Subtype.val '' { y : S₁ | (y : Z) = E ((L y.1).val : X) } := by
    ext z
    simp only [SetLike.mem_coe, mem_constrainedOutSpace_iff, Set.mem_image, Subtype.exists,
      Set.mem_ofPred_eq, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨x₁, hx₁mem, rfl⟩
      have hL : L (E (x₁.val : X)) = x₁ := leftInvE_apply_E E Q hEclosed hEQ x₁
      have hzS₁ : E (x₁.val : X) ∈ S₁ := by
        change L _ ∈ (X₀ : Set (DynSpace E Q hEclosed hEQ))
        rw [hL]
        exact hx₁mem
      exact ⟨hzS₁, by rw [hL]⟩
    · rintro ⟨hzS₁, hzeq⟩
      exact ⟨L z, hzS₁, hzeq.symm⟩
  rw [hset]
  have hcl_sub : IsClosed { y : S₁ | (y : Z) = E ((L y.1).val : X) } := by
    refine isClosed_eq continuous_subtype_val ?_
    have hcont :
        Continuous (fun y : S₁ ↦ E ((EnergySpace.toUnderlying (L y.1) : dynSubspace E Q) : X)) :=
      E.continuous.comp (continuous_subtype_val.comp
        (EnergySpace.toUnderlying.continuous.comp (L.continuous.comp continuous_subtype_val)))
    simpa only [EnergySpace.toUnderlying_apply] using hcont
  exact hS₁.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hcl_sub

private lemma projToDyn_mem_of_mem_graphSpace (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z)
    (A : Z →ₗ.[ℂ] Z) (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (A_a : constrainedDynSubspace E Q A hEclosed hEQ →L[ℂ] algSubspace E)
    (x : constrainedGraphSpace E Q A hEclosed hEQ A_a) :
    projToDyn E Q hEclosed hEQ (x : X) ∈ constrainedDynSubspace E Q A hEclosed hEQ := by
  obtain ⟨x₁, hx₁⟩ := (mem_constrainedGraphSpace_iff E Q A hEclosed hEQ A_a (x : X)).mp x.2
  rw [← hx₁, projToDyn_add_alg E Q hEclosed hEQ _ (A_a x₁).2]
  exact x₁.2

private lemma constrainedGraphIso_right_inv (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z)
    (A : Z →ₗ.[ℂ] Z) (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (A_a : constrainedDynSubspace E Q A hEclosed hEQ →L[ℂ] algSubspace E)
    (x : constrainedGraphSpace E Q A hEclosed hEQ A_a) :
    (⟨constrainedGraphMap E Q A hEclosed hEQ A_a
        ⟨projToDyn E Q hEclosed hEQ (x : X),
          projToDyn_mem_of_mem_graphSpace E Q A hEclosed hEQ A_a x⟩,
      ⟨⟨projToDyn E Q hEclosed hEQ (x : X),
        projToDyn_mem_of_mem_graphSpace E Q A hEclosed hEQ A_a x⟩, rfl⟩⟩ :
      constrainedGraphSpace E Q A hEclosed hEQ A_a) = x := by
  apply Subtype.ext
  obtain ⟨x₁, hx₁⟩ := (mem_constrainedGraphSpace_iff E Q A hEclosed hEQ A_a (x : X)).mp x.2
  have hP : projToDyn E Q hEclosed hEQ (x : X) = (x₁ : DynSpace E Q hEclosed hEQ) := by
    rw [← hx₁]
    exact projToDyn_add_alg E Q hEclosed hEQ _ (A_a x₁).2
  have hx₁eq :
      (⟨projToDyn E Q hEclosed hEQ (x : X),
        projToDyn_mem_of_mem_graphSpace E Q A hEclosed hEQ A_a x⟩ :
        constrainedDynSubspace E Q A hEclosed hEQ) = x₁ :=
    Subtype.ext hP
  dsimp only
  rw [hx₁eq, constrainedGraphMap_apply]
  exact hx₁

/-- Bounded isomorphism `J : X₀ ≃L[ℂ] X_c`. -/
def constrainedGraphIso (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (A_a : constrainedDynSubspace E Q A hEclosed hEQ →L[ℂ] algSubspace E) :
    constrainedDynSubspace E Q A hEclosed hEQ ≃L[ℂ]
      constrainedGraphSpace E Q A hEclosed hEQ A_a where
  toLinearEquiv :=
    { toFun := fun x₁ ↦ ⟨constrainedGraphMap E Q A hEclosed hEQ A_a x₁, ⟨x₁, rfl⟩⟩
      invFun := fun x ↦
        ⟨projToDyn E Q hEclosed hEQ (x : X),
          projToDyn_mem_of_mem_graphSpace E Q A hEclosed hEQ A_a x⟩
      left_inv := fun x₁ ↦ by
        apply Subtype.ext
        dsimp only
        rw [constrainedGraphMap_apply]
        exact projToDyn_add_alg E Q hEclosed hEQ _ (A_a x₁).2
      right_inv := constrainedGraphIso_right_inv E Q A hEclosed hEQ A_a
      map_add' := fun x₁ y₁ ↦
        Subtype.ext (map_add (constrainedGraphMap E Q A hEclosed hEQ A_a) x₁ y₁)
      map_smul' := fun c x₁ ↦
        Subtype.ext (map_smul (constrainedGraphMap E Q A hEclosed hEQ A_a) c x₁) }
  continuous_toFun :=
    Continuous.subtype_mk (constrainedGraphMap E Q A hEclosed hEQ A_a).continuous _
  continuous_invFun :=
    Continuous.subtype_mk ((projToDyn E Q hEclosed hEQ).continuous.comp continuous_subtype_val) _

@[simp]
theorem constrainedGraphIso_apply (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (A_a : constrainedDynSubspace E Q A hEclosed hEQ →L[ℂ] algSubspace E)
    (x₁ : constrainedDynSubspace E Q A hEclosed hEQ) :
    (constrainedGraphIso E Q A hEclosed hEQ A_a x₁ : X) =
      ((x₁ : DynSpace E Q hEclosed hEQ).val : X) + (A_a x₁ : X) := by
  exact constrainedGraphMap_apply E Q A hEclosed hEQ A_a x₁

private lemma leftInvE_mem_of_mem_outSpace (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z)
    (A : Z →ₗ.[ℂ] Z) (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (z : constrainedOutSpace E Q A hEclosed hEQ) :
    leftInvE E Q hEclosed hEQ (z : Z) ∈ constrainedDynSubspace E Q A hEclosed hEQ := by
  obtain ⟨x₁, hx₁⟩ := (mem_constrainedOutSpace_iff E Q A hEclosed hEQ (z : Z)).mp z.2
  rw [← hx₁, leftInvE_apply_E]
  exact x₁.2

private lemma constrainedOutIso_right_inv (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z)
    (A : Z →ₗ.[ℂ] Z) (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (z : constrainedOutSpace E Q A hEclosed hEQ) :
    (⟨E ((leftInvE E Q hEclosed hEQ (z : Z)).val : X),
      (mem_constrainedOutSpace_iff E Q A hEclosed hEQ _).mpr
        ⟨⟨leftInvE E Q hEclosed hEQ (z : Z),
          leftInvE_mem_of_mem_outSpace E Q A hEclosed hEQ z⟩, rfl⟩⟩ :
      constrainedOutSpace E Q A hEclosed hEQ) = z := by
  apply Subtype.ext
  obtain ⟨x₁, hx₁⟩ := (mem_constrainedOutSpace_iff E Q A hEclosed hEQ (z : Z)).mp z.2
  have hL : leftInvE E Q hEclosed hEQ (z : Z) = (x₁ : DynSpace E Q hEclosed hEQ) := by
    rw [← hx₁]
    exact leftInvE_apply_E E Q hEclosed hEQ _
  dsimp only
  rw [hL]
  exact hx₁

/-- Bounded isomorphism `E|_{X₀} : X₀ ≃L[ℂ] Z_c`. -/
def constrainedOutIso (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive) :
    constrainedDynSubspace E Q A hEclosed hEQ ≃L[ℂ]
      constrainedOutSpace E Q A hEclosed hEQ where
  toLinearEquiv :=
    { toFun := fun x₁ ↦
        ⟨E ((x₁ : DynSpace E Q hEclosed hEQ).val : X),
          (mem_constrainedOutSpace_iff E Q A hEclosed hEQ _).mpr ⟨x₁, rfl⟩⟩
      invFun := fun z ↦
        ⟨leftInvE E Q hEclosed hEQ (z : Z),
          leftInvE_mem_of_mem_outSpace E Q A hEclosed hEQ z⟩
      left_inv := fun x₁ ↦ Subtype.ext (leftInvE_apply_E E Q hEclosed hEQ _)
      right_inv := constrainedOutIso_right_inv E Q A hEclosed hEQ
      map_add' := fun x₁ y₁ ↦ by
        apply Subtype.ext
        simp only [Submodule.coe_add, EnergySpace.val_add, map_add]
      map_smul' := fun c x₁ ↦ by
        apply Subtype.ext
        simp only [SetLike.val_smul, EnergySpace.val_smul, map_smul, RingHom.id_apply] }
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hcont : Continuous (fun x₁ : constrainedDynSubspace E Q A hEclosed hEQ ↦
        E ((EnergySpace.toUnderlying (x₁ : DynSpace E Q hEclosed hEQ) : dynSubspace E Q) : X)) :=
      (E.comp (dynSubLiftCLM E Q A hEclosed hEQ)).continuous
    simpa only [EnergySpace.toUnderlying_apply] using hcont
  continuous_invFun :=
    Continuous.subtype_mk ((leftInvE E Q hEclosed hEQ).continuous.comp continuous_subtype_val) _

@[simp]
theorem constrainedOutIso_apply (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (x₁ : constrainedDynSubspace E Q A hEclosed hEQ) :
    (constrainedOutIso E Q A hEclosed hEQ x₁ : Z) =
      E ((x₁ : DynSpace E Q hEclosed hEQ).val : X) := by
  rfl

/-- Restriction `E|_{X_c} : X_c →L[ℂ] Z_c`. -/
def constrainedERestrict (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (A_a : constrainedDynSubspace E Q A hEclosed hEQ →L[ℂ] algSubspace E) :
    constrainedGraphSpace E Q A hEclosed hEQ A_a →L[ℂ]
      constrainedOutSpace E Q A hEclosed hEQ :=
  (constrainedOutIso E Q A hEclosed hEQ).toContinuousLinearMap.comp
    (constrainedGraphIso E Q A hEclosed hEQ A_a).symm.toContinuousLinearMap

@[simp]
theorem constrainedERestrict_apply (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (A_a : constrainedDynSubspace E Q A hEclosed hEQ →L[ℂ] algSubspace E)
    (x : constrainedGraphSpace E Q A hEclosed hEQ A_a) :
    (constrainedERestrict E Q A hEclosed hEQ A_a x : Z) = E (x : X) := by
  obtain ⟨x₁, hx₁⟩ := (mem_constrainedGraphSpace_iff E Q A hEclosed hEQ A_a (x : X)).mp x.2
  have hP : (constrainedGraphIso E Q A hEclosed hEQ A_a).symm x = x₁ :=
    (constrainedGraphIso E Q A hEclosed hEQ A_a).symm_apply_eq.mpr
      (Subtype.ext (by rw [constrainedGraphIso_apply]; exact hx₁.symm))
  change (constrainedOutIso E Q A hEclosed hEQ
    ((constrainedGraphIso E Q A hEclosed hEQ A_a).symm x) : Z) = E (x : X)
  rw [hP, constrainedOutIso_apply, ← hx₁, map_add, (mem_algSubspace_iff E _).mp (A_a x₁).2,
    add_zero]

private lemma constrainedGraph_mem_D_of_mem_dom (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z)
    (A : Z →ₗ.[ℂ] Z) (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (hker0 : { y₁ : constrainedDynSubspace E Q A hEclosed hEQ |
      ∃ x₂ ∈ algSubspace E, ∃ hx₂D : x₂ ∈ constrainedDom E Q A,
        (Q : X →L[ℂ] Z).adjoint (A ⟨Q x₂, ((mem_constrainedDom_iff E Q A x₂).mp hx₂D).1⟩) =
          (tildeE E Q (y₁ : DynSpace E Q hEclosed hEQ).val : X) } = {0})
    (A_a : constrainedDynSubspace E Q A hEclosed hEQ →L[ℂ] algSubspace E)
    (hAa : ∀ (x₁ : constrainedDynSubspace E Q A hEclosed hEQ) (x₂ : X),
      x₂ ∈ algSubspace E →
      ((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂ ∈ constrainedDom E Q A → x₂ = (A_a x₁ : X))
    (x₁ : constrainedDynSubspace E Q A hEclosed hEQ)
    (hx₁ : x₁ ∈ constrainedDynDom E Q A hEclosed hEQ) :
    ((constrainedGraphIso E Q A hEclosed hEQ A_a x₁ :
      constrainedGraphSpace E Q A hEclosed hEQ A_a) : X) ∈ constrainedDom E Q A ∧
      A ⟨Q ((constrainedGraphIso E Q A hEclosed hEQ A_a x₁ :
          constrainedGraphSpace E Q A hEclosed hEQ A_a) : X),
        ((mem_constrainedDom_iff E Q A _).mp (by
          obtain ⟨x₂, hx₂, hxD, _⟩ := (mem_constrainedDynDom_iff E Q A hEclosed hEQ x₁).mp hx₁
          have hx₂eq := hAa x₁ x₂ hx₂ hxD
          rw [constrainedGraphIso_apply, ← hx₂eq]
          exact hxD)).1⟩ =
        E ((constrainedDynOp E Q A hEclosed hEQ hker0 ⟨x₁, hx₁⟩ :
          constrainedDynSubspace E Q A hEclosed hEQ) : DynSpace E Q hEclosed hEQ).val := by
  obtain ⟨x₂, hx₂, hxD, hxmem⟩ := (mem_constrainedDynDom_iff E Q A hEclosed hEQ x₁).mp hx₁
  have hx₂eq : x₂ = (A_a x₁ : X) := hAa x₁ x₂ hx₂ hxD
  have hJxD :
      ((constrainedGraphIso E Q A hEclosed hEQ A_a x₁ :
        constrainedGraphSpace E Q A hEclosed hEQ A_a) : X) ∈ constrainedDom E Q A := by
    rw [constrainedGraphIso_apply, ← hx₂eq]
    exact hxD
  refine ⟨hJxD, ?_⟩
  have hred := constrainedDynOp_apply_eq E Q A hEclosed hEQ hker0 ⟨x₁, hx₁⟩ hx₂ hxD hxmem
  have hval := congrArg Subtype.val hred
  rw [coe_tildeE_apply] at hval
  have hdomEq :
      (⟨Q ((constrainedGraphIso E Q A hEclosed hEQ A_a x₁ :
          constrainedGraphSpace E Q A hEclosed hEQ A_a) : X),
        ((mem_constrainedDom_iff E Q A _).mp hJxD).1⟩ : A.domain) =
        ⟨Q (((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂),
          ((mem_constrainedDom_iff E Q A _).mp hxD).1⟩ := by
    apply Subtype.ext
    dsimp only
    rw [constrainedGraphIso_apply, hx₂eq]
  have hQadj :
      (Q : X →L[ℂ] Z).adjoint
          (A ⟨Q ((constrainedGraphIso E Q A hEclosed hEQ A_a x₁ :
              constrainedGraphSpace E Q A hEclosed hEQ A_a) : X),
            ((mem_constrainedDom_iff E Q A _).mp hJxD).1⟩) =
        (Q : X →L[ℂ] Z).adjoint
          (E ((constrainedDynOp E Q A hEclosed hEQ hker0
            ⟨x₁, constrainedDynOp_domain E Q A hEclosed hEQ hker0 ▸ hx₁⟩ :
            constrainedDynSubspace E Q A hEclosed hEQ) : DynSpace E Q hEclosed hEQ).val) := by
    dsimp only at hval
    rw [congrArg A hdomEq, ← hval]
  exact adjoint_equiv_injective Q hQadj

private lemma constrainedOpXcSub_mem_A_dom (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (hker0 : { y₁ : constrainedDynSubspace E Q A hEclosed hEQ |
      ∃ x₂ ∈ algSubspace E, ∃ hx₂D : x₂ ∈ constrainedDom E Q A,
        (Q : X →L[ℂ] Z).adjoint (A ⟨Q x₂, ((mem_constrainedDom_iff E Q A x₂).mp hx₂D).1⟩) =
          (tildeE E Q (y₁ : DynSpace E Q hEclosed hEQ).val : X) } = {0})
    (A_a : constrainedDynSubspace E Q A hEclosed hEQ →L[ℂ] algSubspace E)
    (hAa : ∀ (x₁ : constrainedDynSubspace E Q A hEclosed hEQ) (x₂ : X),
      x₂ ∈ algSubspace E →
      ((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂ ∈ constrainedDom E Q A → x₂ = (A_a x₁ : X))
    (x : (constrainedDynDom E Q A hEclosed hEQ).comap
      (constrainedGraphIso E Q A hEclosed hEQ A_a).symm.toLinearMap) :
    Q ((x : constrainedGraphSpace E Q A hEclosed hEQ A_a) : X) ∈ A.domain := by
  let x₁ := (constrainedGraphIso E Q A hEclosed hEQ A_a).symm
    (x : constrainedGraphSpace E Q A hEclosed hEQ A_a)
  have hx₁ : x₁ ∈ constrainedDynDom E Q A hEclosed hEQ := x.2
  have hJx := constrainedGraph_mem_D_of_mem_dom E Q A hEclosed hEQ hker0 A_a hAa x₁ hx₁
  have heq : (x : constrainedGraphSpace E Q A hEclosed hEQ A_a) =
      constrainedGraphIso E Q A hEclosed hEQ A_a x₁ :=
    ((constrainedGraphIso E Q A hEclosed hEQ A_a).apply_symm_apply _).symm
  rw [heq]
  exact ((mem_constrainedDom_iff E Q A _).mp hJx.1).1

/-- Constrained operator `A_c : D(A_c) ⊂ X_c → Z_c` with `D(A_c) = J(D(A₀))` and
`A_c(J x₁) = A Q (J x₁)`. -/
def constrainedOpXcSub (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (hker0 : { y₁ : constrainedDynSubspace E Q A hEclosed hEQ |
      ∃ x₂ ∈ algSubspace E, ∃ hx₂D : x₂ ∈ constrainedDom E Q A,
        (Q : X →L[ℂ] Z).adjoint (A ⟨Q x₂, ((mem_constrainedDom_iff E Q A x₂).mp hx₂D).1⟩) =
          (tildeE E Q (y₁ : DynSpace E Q hEclosed hEQ).val : X) } = {0})
    (A_a : constrainedDynSubspace E Q A hEclosed hEQ →L[ℂ] algSubspace E)
    (hAa : ∀ (x₁ : constrainedDynSubspace E Q A hEclosed hEQ) (x₂ : X),
      x₂ ∈ algSubspace E →
      ((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂ ∈ constrainedDom E Q A → x₂ = (A_a x₁ : X)) :
    constrainedGraphSpace E Q A hEclosed hEQ A_a →ₗ.[ℂ]
      constrainedOutSpace E Q A hEclosed hEQ where
  domain :=
    (constrainedDynDom E Q A hEclosed hEQ).comap
      (constrainedGraphIso E Q A hEclosed hEQ A_a).symm.toLinearMap
  toFun :=
    { toFun := fun x ↦
        let x₁ := (constrainedGraphIso E Q A hEclosed hEQ A_a).symm (x :
          constrainedGraphSpace E Q A hEclosed hEQ A_a)
        have hx₁ : x₁ ∈ constrainedDynDom E Q A hEclosed hEQ := x.2
        have hJx := constrainedGraph_mem_D_of_mem_dom E Q A hEclosed hEQ hker0 A_a hAa x₁ hx₁
        have hQx : Q ((x : constrainedGraphSpace E Q A hEclosed hEQ A_a) : X) ∈ A.domain :=
          constrainedOpXcSub_mem_A_dom E Q A hEclosed hEQ hker0 A_a hAa x
        ⟨A ⟨Q ((x : constrainedGraphSpace E Q A hEclosed hEQ A_a) : X), hQx⟩, by
          have heq : (x : constrainedGraphSpace E Q A hEclosed hEQ A_a) =
              constrainedGraphIso E Q A hEclosed hEQ A_a x₁ :=
            ((constrainedGraphIso E Q A hEclosed hEQ A_a).apply_symm_apply _).symm
          have hdomEq :
              (⟨Q ((x : constrainedGraphSpace E Q A hEclosed hEQ A_a) : X), hQx⟩ : A.domain) =
                ⟨Q ((constrainedGraphIso E Q A hEclosed hEQ A_a x₁ :
                  constrainedGraphSpace E Q A hEclosed hEQ A_a) : X),
                  ((mem_constrainedDom_iff E Q A _).mp hJx.1).1⟩ := by
            apply Subtype.ext
            dsimp only
            rw [heq]
          rw [congrArg A hdomEq, hJx.2]
          exact (mem_constrainedOutSpace_iff E Q A hEclosed hEQ _).mpr
            ⟨constrainedDynOp E Q A hEclosed hEQ hker0
              ⟨x₁, constrainedDynOp_domain E Q A hEclosed hEQ hker0 ▸ hx₁⟩, rfl⟩⟩
      map_add' := fun x y ↦ by
        apply Subtype.ext
        have hx := constrainedOpXcSub_mem_A_dom E Q A hEclosed hEQ hker0 A_a hAa x
        have hy := constrainedOpXcSub_mem_A_dom E Q A hEclosed hEQ hker0 A_a hAa y
        have hxy := constrainedOpXcSub_mem_A_dom E Q A hEclosed hEQ hker0 A_a hAa (x + y)
        have hdom :
            (⟨Q (((x + y : _) : constrainedGraphSpace E Q A hEclosed hEQ A_a) : X), hxy⟩ :
                A.domain) =
              ⟨Q ((x : constrainedGraphSpace E Q A hEclosed hEQ A_a) : X), hx⟩ +
              ⟨Q ((y : constrainedGraphSpace E Q A hEclosed hEQ A_a) : X), hy⟩ := by
          apply Subtype.ext
          change Q ((x : X) + (y : X)) = Q (x : X) + Q (y : X)
          exact map_add Q (x : X) (y : X)
        change A ⟨Q (((x + y : _) : constrainedGraphSpace E Q A hEclosed hEQ A_a) : X), hxy⟩ =
          A ⟨Q ((x : constrainedGraphSpace E Q A hEclosed hEQ A_a) : X), hx⟩ +
          A ⟨Q ((y : constrainedGraphSpace E Q A hEclosed hEQ A_a) : X), hy⟩
        rw [congrArg A hdom, A.map_add]
      map_smul' := fun c x ↦ by
        apply Subtype.ext
        have hx := constrainedOpXcSub_mem_A_dom E Q A hEclosed hEQ hker0 A_a hAa x
        have hcx := constrainedOpXcSub_mem_A_dom E Q A hEclosed hEQ hker0 A_a hAa (c • x)
        have hdom :
            (⟨Q (((c • x : _) : constrainedGraphSpace E Q A hEclosed hEQ A_a) : X), hcx⟩ :
                A.domain) =
              c • ⟨Q ((x : constrainedGraphSpace E Q A hEclosed hEQ A_a) : X), hx⟩ := by
          apply Subtype.ext
          change Q (c • (x : X)) = c • Q (x : X)
          exact map_smul Q c (x : X)
        change A ⟨Q (((c • x : _) : constrainedGraphSpace E Q A hEclosed hEQ A_a) : X), hcx⟩ =
          c • A ⟨Q ((x : constrainedGraphSpace E Q A hEclosed hEQ A_a) : X), hx⟩
        rw [congrArg A hdom, A.map_smul] }

@[simp]
theorem mem_constrainedOpXcSub_domain_iff (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (hker0 : { y₁ : constrainedDynSubspace E Q A hEclosed hEQ |
      ∃ x₂ ∈ algSubspace E, ∃ hx₂D : x₂ ∈ constrainedDom E Q A,
        (Q : X →L[ℂ] Z).adjoint (A ⟨Q x₂, ((mem_constrainedDom_iff E Q A x₂).mp hx₂D).1⟩) =
          (tildeE E Q (y₁ : DynSpace E Q hEclosed hEQ).val : X) } = {0})
    (A_a : constrainedDynSubspace E Q A hEclosed hEQ →L[ℂ] algSubspace E)
    (hAa : ∀ (x₁ : constrainedDynSubspace E Q A hEclosed hEQ) (x₂ : X),
      x₂ ∈ algSubspace E →
      ((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂ ∈ constrainedDom E Q A → x₂ = (A_a x₁ : X))
    (x : constrainedGraphSpace E Q A hEclosed hEQ A_a) :
    x ∈ (constrainedOpXcSub E Q A hEclosed hEQ hker0 A_a hAa).domain ↔
      (constrainedGraphIso E Q A hEclosed hEQ A_a).symm x ∈
        constrainedDynDom E Q A hEclosed hEQ := by
  rfl

/-- **Theorem 6**: under the hypotheses of Theorem 5 and a
bounded reconstruction `A_a : X₀ →L[ℂ] X₂` with `x₂ = A_a x₁` whenever `x₁ ∈ X₀, x₂ ∈ X₂,
x₁ + x₂ ∈ D`, the spaces `X_c` and `Z_c` are closed Hilbert subspaces, and `A_c` is closed,
densely defined, and `E`-radial with respect to `(X_c, Z_c)`. -/
theorem constrained_subspace_eRadial (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (hdiss : ∀ x : X, (hx : x ∈ constrainedDom E Q A) →
      (⟪(Q : X →L[ℂ] Z).adjoint (A ⟨Q x, ((mem_constrainedDom_iff E Q A x).mp hx).1⟩),
        x⟫_ℂ).re ≤ 0)
    (hker0 : { y₁ : constrainedDynSubspace E Q A hEclosed hEQ |
      ∃ x₂ ∈ algSubspace E, ∃ hx₂D : x₂ ∈ constrainedDom E Q A,
        (Q : X →L[ℂ] Z).adjoint (A ⟨Q x₂, ((mem_constrainedDom_iff E Q A x₂).mp hx₂D).1⟩) =
          (tildeE E Q (y₁ : DynSpace E Q hEclosed hEQ).val : X) } = {0})
    (hrange0 : ∀ y₁ : constrainedDynSubspace E Q A hEclosed hEQ,
      ∃ x : X, ∃ hx : Q x ∈ A.domain,
        E x - A ⟨Q x, hx⟩ = E ((y₁ : DynSpace E Q hEclosed hEQ).val : X))
    (A_a : constrainedDynSubspace E Q A hEclosed hEQ →L[ℂ] algSubspace E)
    (hAa : ∀ (x₁ : constrainedDynSubspace E Q A hEclosed hEQ) (x₂ : X),
      x₂ ∈ algSubspace E →
      ((x₁ : DynSpace E Q hEclosed hEQ).val : X) + x₂ ∈ constrainedDom E Q A → x₂ = (A_a x₁ : X)) :
    IsClosed (constrainedGraphSpace E Q A hEclosed hEQ A_a : Set X) ∧
      IsClosed (constrainedOutSpace E Q A hEclosed hEQ : Set Z) ∧
      (constrainedOpXcSub E Q A hEclosed hEQ hker0 A_a hAa).IsClosed ∧
      Dense ((constrainedOpXcSub E Q A hEclosed hEQ hker0 A_a hAa).domain :
        Set (constrainedGraphSpace E Q A hEclosed hEQ A_a)) ∧
      IsERadial (constrainedERestrict E Q A hEclosed hEQ A_a)
        (constrainedOpXcSub E Q A hEclosed hEQ hker0 A_a hAa) := by
  have _ : CompleteSpace (dynSubspace E Q) :=
    (isClosed_dynSubspace E Q hEclosed).completeSpace_coe
  have _ : CompleteSpace (constrainedDynSubspace E Q A hEclosed hEQ) :=
    (isClosed_constrainedDynSubspace E Q A hEclosed hEQ).completeSpace_coe
  have hclXc := isClosed_constrainedGraphSpace E Q A hEclosed hEQ A_a
  have hclZc := isClosed_constrainedOutSpace E Q A hEclosed hEQ
  have _ : CompleteSpace (constrainedGraphSpace E Q A hEclosed hEQ A_a) := hclXc.completeSpace_coe
  have _ : CompleteSpace (constrainedOutSpace E Q A hEclosed hEQ) := hclZc.completeSpace_coe
  have hA₀ : GeneratesContractionSemigroup (constrainedDynOp E Q A hEclosed hEQ hker0) :=
    constrained_subspace_semigroup E Q A hEclosed hEQ hdiss hker0 hrange0
  let J := constrainedGraphIso E Q A hEclosed hEQ A_a
  let E_Y := constrainedOutIso E Q A hEclosed hEQ
  let E_c := constrainedERestrict E Q A hEclosed hEQ A_a
  let A_c := constrainedOpXcSub E Q A hEclosed hEQ hker0 A_a hAa
  have hE_comm : ∀ y : constrainedDynSubspace E Q A hEclosed hEQ, E_c (J y) = E_Y y := by
    intro y
    apply Subtype.ext
    rw [constrainedERestrict_apply, constrainedGraphIso_apply, constrainedOutIso_apply, map_add,
      (mem_algSubspace_iff E _).mp (A_a y).2, add_zero]
  have hdom_comm :
      ∀ x : constrainedGraphSpace E Q A hEclosed hEQ A_a,
        x ∈ A_c.domain ↔ J.symm x ∈ (constrainedDynOp E Q A hEclosed hEQ hker0).domain := by
    intro x
    rfl
  have hA_comm :
      ∀ (y : constrainedDynSubspace E Q A hEclosed hEQ)
        (hyB : y ∈ (constrainedDynOp E Q A hEclosed hEQ hker0).domain)
        (hyA : J y ∈ A_c.domain),
        A_c ⟨J y, hyA⟩ = E_Y ((constrainedDynOp E Q A hEclosed hEQ hker0) ⟨y, hyB⟩) := by
    intro y hyB hyA
    apply Subtype.ext
    have hJx := constrainedGraph_mem_D_of_mem_dom E Q A hEclosed hEQ hker0 A_a hAa y hyB
    change A ⟨Q (J y : X), _⟩ =
      E ((constrainedDynOp E Q A hEclosed hEQ hker0 ⟨y, hyB⟩ :
        constrainedDynSubspace E Q A hEclosed hEQ) : DynSpace E Q hEclosed hEQ).val
    exact hJx.2
  obtain ⟨hAcl, hAdense, hERad⟩ :=
    isClosed_dense_isERadial_of_conjugate hA₀ J E_Y E_c A_c hE_comm hdom_comm hA_comm
  exact ⟨hclXc, hclZc, hAcl, hAdense, hERad⟩

end Theorem6

end Papers.arxiv_2611_12721

end
