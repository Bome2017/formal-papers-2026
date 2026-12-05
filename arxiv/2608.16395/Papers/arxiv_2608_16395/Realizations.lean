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

public import Papers.arxiv_2608_16395.OrderUnitAndOperatorSystem
public import TauCeti.Analysis.InnerProductSpace.UltraweakTopology
public import TauCeti.Analysis.Normed.Module.Dual.KreinSmulian
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.HilbertSum
import TauCeti.Analysis.Normed.Lp.MapCLM

/-!
# Order-Unit Norms, Completeness, and Basic Realization Preliminaries

Formalization of the order-unit norm and Banach completeness preliminaries plus Lemma 4.4 from
Section 4.3 (`duality.tex` lines 1075–1101) of Markus Dannemüller and Tim Netzer,
*Operator Systems in Duality* (`arXiv:2608.16395`):
- Matrix-level and level-1 order-unit norms (`OperatorSystem.orderUnitNorm`), contractivity under
  unital positive maps, closedness of the order-unit ball in `WeakBilin`, and completeness of
  `OrderUnitSpace C` when its unit ball is weakly compact.
- Lemma 4.4 (`finiteDimensional_range_of_weak_to_norm_continuous`,
  `finiteDimensional_of_weak_to_norm_continuous_injective`): any linear map
  `ρ : V →ₗ[ℝ] selfAdjoint (H →L[ℂ] H)` continuous from `WeakBilin B` to the operator norm
  topology has finite-dimensional range (and forces `FiniteDimensional ℝ V` when injective).
- Finite-dimensional Hermitian matrix operator system `herMatOperatorSystem` and `ℓ^∞`-product
  operator system `ellInftyHerMatOperatorSystem` used in `ProductRealizations` and
  `WeakStarRealizations`.

## Main declarations

- `Papers.arxiv_2608_16395.OperatorSystem.orderUnitNorm`,
  `Papers.arxiv_2608_16395.OrderUnitSpace`: order-unit norm and normed-space wrapper.
- `Papers.arxiv_2608_16395.finiteDimensional_range_of_weak_to_norm_continuous`,
  `Papers.arxiv_2608_16395.finiteDimensional_of_weak_to_norm_continuous_injective`: Lemma 4.4.
- `Papers.arxiv_2608_16395.herMatOperatorSystem`,
  `Papers.arxiv_2608_16395.ellInftyHerMatOperatorSystem`: finite-matrix and `ℓ^∞`-product
  operator systems.

## Source correspondence

- `duality.tex`, Section 2.2 (lines 317–321) and Section 4.3
  (Lemma 4.4, lines 1075–1103).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Filter Function Matrix Set TensorProduct Topology
open scoped ENNReal InnerProduct InnerProductSpace Kronecker MatrixOrder NNReal lp

namespace Papers.arxiv_2608_16395

section OrderUnitNormSpace

/-- Left inverse `HerSpace 1 V →ₗ[ℝ] V` sending `A ⊗ₜ v ↦ (A 0 0).re • v`. -/
def herSpaceOneProj (V : Type*) [AddCommGroup V] [Module ℝ V] : HerSpace 1 V →ₗ[ℝ] V :=
  TensorProduct.lift
    { toFun := fun A ↦ ((A : Matrix (Fin 1) (Fin 1) ℂ) 0 0).re • LinearMap.id
      map_add' := fun A B ↦ LinearMap.ext fun v ↦ by
        simp [AddSubgroup.coe_add, Complex.add_re, add_smul]
      map_smul' := fun r A ↦ LinearMap.ext fun v ↦ by
        simp [selfAdjoint.val_smul, Complex.real_smul, smul_smul] }

@[simp, grind =] theorem herSpaceOneProj_tmul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : HerMat 1) (v : V) :
    herSpaceOneProj V (A ⊗ₜ[ℝ] v) = ((A : Matrix (Fin 1) (Fin 1) ℂ) 0 0).re • v := rfl

/-- Canonical linear equivalence `V ≃ₗ[ℝ] HerSpace 1 V` sending `v ↦ (1 : HerMat 1) ⊗ₜ[ℝ] v`. -/
def herSpaceOneEquiv (V : Type*) [AddCommGroup V] [Module ℝ V] : V ≃ₗ[ℝ] HerSpace 1 V where
  toFun v := (1 : HerMat 1) ⊗ₜ[ℝ] v
  map_add' _ _ := TensorProduct.tmul_add _ _ _
  map_smul' _ _ := TensorProduct.tmul_smul _ _ _
  invFun := herSpaceOneProj V
  left_inv v := by simp
  right_inv a := by
    induction a using TensorProduct.inductionOn with
    | tmul A v =>
      have hA : A = (((A : Matrix (Fin 1) (Fin 1) ℂ) 0 0).re) • (1 : HerMat 1) := by
        apply Subtype.ext
        ext i j
        fin_cases i; fin_cases j
        have hherm : (A : Matrix (Fin 1) (Fin 1) ℂ)ᴴ = (A : Matrix (Fin 1) (Fin 1) ℂ) := by
          rw [← Matrix.star_eq_conjTranspose]; exact A.2.star_eq
        have h00 : starRingEnd ℂ ((A : Matrix (Fin 1) (Fin 1) ℂ) 0 0) =
            (A : Matrix (Fin 1) (Fin 1) ℂ) 0 0 := by
          have h := congrFun (congrFun hherm 0) 0
          simpa [conjTranspose_apply] using h
        have him : ((A : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im = 0 :=
          Complex.conj_eq_iff_im.mp h00
        exact Complex.ext (by simp) (by simp [him])
      change (1 : HerMat 1) ⊗ₜ[ℝ] (herSpaceOneProj V (A ⊗ₜ[ℝ] v)) = A ⊗ₜ[ℝ] v
      rw [herSpaceOneProj_tmul, ← TensorProduct.smul_tmul]
      congr 1
      exact hA.symm
    | add a₁ a₂ ha₁ ha₂ =>
      change (1 : HerMat 1) ⊗ₜ[ℝ] (herSpaceOneProj V (a₁ + a₂)) = a₁ + a₂
      rw [map_add, TensorProduct.tmul_add]
      exact congrArg₂ (· + ·) ha₁ ha₂

@[simp, grind =] theorem herSpaceOneEquiv_apply {V : Type*} [AddCommGroup V] [Module ℝ V] (v : V) :
    herSpaceOneEquiv V v = (1 : HerMat 1) ⊗ₜ[ℝ] v := rfl

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The order-unit norm on `V` induced by `C : OperatorSystem V` at matrix level `1`. -/
def OperatorSystem.orderUnitNorm (C : OperatorSystem V) (v : V) : ℝ :=
  Papers.arxiv_2608_16395.orderUnitNorm (C.aous 1) (herSpaceOneEquiv V v)

theorem OperatorSystem.orderUnitNorm_nonneg (C : OperatorSystem V) (v : V) :
    0 ≤ C.orderUnitNorm v :=
  Papers.arxiv_2608_16395.orderUnitNorm_nonneg (C.aous 1) _

theorem OperatorSystem.orderUnitNorm_eq_zero_iff (C : OperatorSystem V) (v : V) :
    C.orderUnitNorm v = 0 ↔ v = 0 := by
  rw [OperatorSystem.orderUnitNorm, Papers.arxiv_2608_16395.orderUnitNorm_eq_zero_iff]
  exact (herSpaceOneEquiv V).map_eq_zero_iff

theorem OperatorSystem.orderUnitNorm_neg (C : OperatorSystem V) (v : V) :
    C.orderUnitNorm (-v) = C.orderUnitNorm v := by
  simp [OperatorSystem.orderUnitNorm, map_neg, Papers.arxiv_2608_16395.orderUnitNorm_neg]

theorem OperatorSystem.orderUnitNorm_smul (C : OperatorSystem V) (r : ℝ) (v : V) :
    C.orderUnitNorm (r • v) = |r| * C.orderUnitNorm v := by
  simp [OperatorSystem.orderUnitNorm, map_smul, Papers.arxiv_2608_16395.orderUnitNorm_smul]

theorem OperatorSystem.orderUnitNorm_add_le (C : OperatorSystem V) (u v : V) :
    C.orderUnitNorm (u + v) ≤ C.orderUnitNorm u + C.orderUnitNorm v := by
  simp only [OperatorSystem.orderUnitNorm, map_add]
  exact Papers.arxiv_2608_16395.orderUnitNorm_add_le (C.aous 1) _ _

theorem OperatorSystem.orderUnitNorm_le_one_iff (C : OperatorSystem V) (v : V) :
    C.orderUnitNorm v ≤ 1 ↔
      herUnit 1 C.unit + herSpaceOneEquiv V v ∈ C.cone 1 ∧
        herUnit 1 C.unit - herSpaceOneEquiv V v ∈ C.cone 1 := by
  constructor
  · intro hle
    have h1 : C.orderUnitNorm v • herUnit 1 C.unit + herSpaceOneEquiv V v ∈ C.cone 1 := by
      have h := orderUnitNorm_smul_unit_add_mem (C.aous 1) (herSpaceOneEquiv V v)
      rwa [C.aous_cone 1, C.aous_unit 1] at h
    have h2 : C.orderUnitNorm v • herUnit 1 C.unit - herSpaceOneEquiv V v ∈ C.cone 1 := by
      have h := orderUnitNorm_smul_unit_sub_mem (C.aous 1) (herSpaceOneEquiv V v)
      rwa [C.aous_cone 1, C.aous_unit 1] at h
    have hdiff : (1 - C.orderUnitNorm v) • herUnit 1 C.unit ∈ C.cone 1 := by
      rw [← C.aous_cone 1, ← C.aous_unit 1]
      exact (C.aous 1).cone.smul_mem (sub_nonneg.mpr hle) (C.aous 1).unit_mem
    refine ⟨?_, ?_⟩
    · have heq : herUnit 1 C.unit + herSpaceOneEquiv V v =
          (C.orderUnitNorm v • herUnit 1 C.unit + herSpaceOneEquiv V v) +
            (1 - C.orderUnitNorm v) • herUnit 1 C.unit := by
        module
      rw [heq]; exact (C.cone 1).add_mem h1 hdiff
    · have heq : herUnit 1 C.unit - herSpaceOneEquiv V v =
          (C.orderUnitNorm v • herUnit 1 C.unit - herSpaceOneEquiv V v) +
            (1 - C.orderUnitNorm v) • herUnit 1 C.unit := by
        module
      rw [heq]; exact (C.cone 1).add_mem h2 hdiff
  · rintro ⟨hadd, hsub⟩
    refine orderUnitNorm_le (C.aous 1) zero_lt_one ?_ ?_
    · rw [C.aous_cone 1, C.aous_unit 1, one_smul]; exact hadd
    · rw [C.aous_cone 1, C.aous_unit 1, one_smul]; exact hsub

/-- Any unital `1`-positive linear map between operator systems is contractive for
`orderUnitNorm`. -/
theorem OperatorSystem.orderUnitNorm_map_le {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {C₁ : OperatorSystem V₁} {C₂ : OperatorSystem V₂}
    {ψ : V₁ →ₗ[ℝ] V₂} (hunital : C₁.IsUnital C₂ ψ) (hpos : C₁.IsMPositive C₂ 1 ψ) (v : V₁) :
    C₂.orderUnitNorm (ψ v) ≤ C₁.orderUnitNorm v := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hr : 0 < C₁.orderUnitNorm v + ε :=
    add_pos_of_nonneg_of_pos (C₁.orderUnitNorm_nonneg v) hε
  have h1 : (C₁.orderUnitNorm v + ε) • herUnit 1 C₁.unit + herSpaceOneEquiv V₁ v ∈ C₁.cone 1 := by
    have h0 := orderUnitNorm_smul_unit_add_mem (C₁.aous 1) (herSpaceOneEquiv V₁ v)
    rw [C₁.aous_cone 1, C₁.aous_unit 1] at h0
    have heq : (C₁.orderUnitNorm v + ε) • herUnit 1 C₁.unit + herSpaceOneEquiv V₁ v =
        (C₁.orderUnitNorm v • herUnit 1 C₁.unit + herSpaceOneEquiv V₁ v) +
          ε • herUnit 1 C₁.unit := by rw [add_smul]; abel
    rw [heq]
    refine (C₁.cone 1).add_mem h0 ?_
    rw [← C₁.aous_cone 1, ← C₁.aous_unit 1]
    exact (C₁.aous 1).cone.smul_mem hε.le (C₁.aous 1).unit_mem
  have h2 : (C₁.orderUnitNorm v + ε) • herUnit 1 C₁.unit - herSpaceOneEquiv V₁ v ∈ C₁.cone 1 := by
    have h0 := orderUnitNorm_smul_unit_sub_mem (C₁.aous 1) (herSpaceOneEquiv V₁ v)
    rw [C₁.aous_cone 1, C₁.aous_unit 1] at h0
    have heq : (C₁.orderUnitNorm v + ε) • herUnit 1 C₁.unit - herSpaceOneEquiv V₁ v =
        (C₁.orderUnitNorm v • herUnit 1 C₁.unit - herSpaceOneEquiv V₁ v) +
          ε • herUnit 1 C₁.unit := by rw [add_smul]; abel
    rw [heq]
    refine (C₁.cone 1).add_mem h0 ?_
    rw [← C₁.aous_cone 1, ← C₁.aous_unit 1]
    exact (C₁.aous 1).cone.smul_mem hε.le (C₁.aous 1).unit_mem
  have hmap1 : ampMap 1 ψ
      ((C₁.orderUnitNorm v + ε) • herUnit 1 C₁.unit + herSpaceOneEquiv V₁ v) ∈ C₂.cone 1 :=
    hpos ⟨_, h1, rfl⟩
  have hmap2 : ampMap 1 ψ
      ((C₁.orderUnitNorm v + ε) • herUnit 1 C₁.unit - herSpaceOneEquiv V₁ v) ∈ C₂.cone 1 :=
    hpos ⟨_, h2, rfl⟩
  have hun : ampMap 1 ψ (herUnit 1 C₁.unit) = herUnit 1 C₂.unit := by
    rw [herUnit_def, ampMap_tmul, hunital, herUnit_def]
  have hv : ampMap 1 ψ (herSpaceOneEquiv V₁ v) = herSpaceOneEquiv V₂ (ψ v) := by
    simp [herSpaceOneEquiv_apply, ampMap_tmul]
  rw [map_add, map_smul, hun, hv] at hmap1
  rw [map_sub, map_smul, hun, hv] at hmap2
  refine orderUnitNorm_le (C₂.aous 1) hr ?_ ?_
  · rw [C₂.aous_cone 1, C₂.aous_unit 1]; exact hmap1
  · rw [C₂.aous_cone 1, C₂.aous_unit 1]; exact hmap2

/-- When `(C, D)` is an operator system duality, the order-unit norm unit ball
`{v : V | C.orderUnitNorm v ≤ 1}` has closed image in `WeakBilin hCD.pairing`. -/
theorem isClosed_orderUnitBall {C : OperatorSystem V} {D : OperatorSystem W}
    (hCD : OperatorSystemDuality C D) :
    IsClosed (X := WeakBilin hCD.pairing)
      ((toWeakBilin hCD.pairing) '' {v : V | C.orderUnitNorm v ≤ 1}) := by
  let B := hCD.pairing
  let B₁ := matrixDualPairing B 1
  have hcl : IsClosed (X := WeakBilin B₁) ((toWeakBilin B₁) '' (C.cone 1 : Set (HerSpace 1 V))) :=
    (hCD.levelwise_conic 1).isClosed_left
  let φPlus : WeakBilin B → WeakBilin B₁ := fun v ↦
    toWeakBilin B₁ (herUnit 1 C.unit + herSpaceOneEquiv V ((toWeakBilin B).symm v))
  let φMinus : WeakBilin B → WeakBilin B₁ := fun v ↦
    toWeakBilin B₁ (herUnit 1 C.unit - herSpaceOneEquiv V ((toWeakBilin B).symm v))
  have hcontPlus : Continuous φPlus := by
    refine WeakBilin.continuous_of_continuous_eval B₁ fun b ↦ ?_
    have heq : (fun v : WeakBilin B ↦ B₁ (φPlus v) b) =
        fun v : WeakBilin B ↦
          B₁ (herUnit 1 C.unit) b + B ((toWeakBilin B).symm v) (herSpaceOneProj W b) := by
      ext v
      change B₁ (herUnit 1 C.unit + (1 : HerMat 1) ⊗ₜ[ℝ] ((toWeakBilin B).symm v)) b = _
      rw [map_add, LinearMap.add_apply]
      congr 1
      induction b using TensorProduct.inductionOn with
      | tmul A w =>
        simp [B₁, matrixDualPairing_tmul, herTracePairing_apply, Matrix.trace_fin_one, smul_eq_mul]
      | add b₁ b₂ hb₁ hb₂ => simp only [map_add, hb₁, hb₂]
    rw [heq]
    exact continuous_const.add (WeakBilin.eval_continuous B _)
  have hcontMinus : Continuous φMinus := by
    refine WeakBilin.continuous_of_continuous_eval B₁ fun b ↦ ?_
    have heq : (fun v : WeakBilin B ↦ B₁ (φMinus v) b) =
        fun v : WeakBilin B ↦
          B₁ (herUnit 1 C.unit) b - B ((toWeakBilin B).symm v) (herSpaceOneProj W b) := by
      ext v
      change B₁ (herUnit 1 C.unit - (1 : HerMat 1) ⊗ₜ[ℝ] ((toWeakBilin B).symm v)) b = _
      rw [map_sub, LinearMap.sub_apply]
      congr 1
      induction b using TensorProduct.inductionOn with
      | tmul A w =>
        simp [B₁, matrixDualPairing_tmul, herTracePairing_apply, Matrix.trace_fin_one, smul_eq_mul]
      | add b₁ b₂ hb₁ hb₂ => simp only [map_add, hb₁, hb₂]
    rw [heq]
    exact continuous_const.sub (WeakBilin.eval_continuous B _)
  have himg : ((toWeakBilin B) '' {v : V | C.orderUnitNorm v ≤ 1}) =
      (φPlus ⁻¹' ((toWeakBilin B₁) '' (C.cone 1 : Set (HerSpace 1 V)))) ∩
        (φMinus ⁻¹' ((toWeakBilin B₁) '' (C.cone 1 : Set (HerSpace 1 V)))) := by
    ext x
    simp only [mem_image, mem_ofPred_eq, C.orderUnitNorm_le_one_iff, mem_inter_iff, mem_preimage,
      SetLike.mem_coe, φPlus, φMinus]
    refine ⟨?_, ?_⟩
    · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩
    · rintro ⟨⟨a₁, ha₁, h1⟩, ⟨a₂, ha₂, h2⟩⟩
      refine ⟨(toWeakBilin B).symm x, ⟨?_, ?_⟩, rfl⟩
      · have h := (toWeakBilin B₁).injective h1; simpa [h] using ha₁
      · have h := (toWeakBilin B₁).injective h2; simpa [h] using ha₂
  rw [himg]
  exact (hcl.preimage hcontPlus).inter (hcl.preimage hcontMinus)

/-- Type synonym equipping `V` with the norm `C.orderUnitNorm`. -/
def OrderUnitSpace (_C : OperatorSystem V) := V

namespace OrderUnitSpace

instance (C : OperatorSystem V) : AddCommGroup (OrderUnitSpace C) :=
  inferInstanceAs (AddCommGroup V)

instance (C : OperatorSystem V) : Module ℝ (OrderUnitSpace C) :=
  inferInstanceAs (Module ℝ V)

/-- Linear equivalence between `V` and `OrderUnitSpace C`. -/
def equiv (C : OperatorSystem V) : V ≃ₗ[ℝ] OrderUnitSpace C := LinearEquiv.refl ℝ V

instance (C : OperatorSystem V) : NormedAddCommGroup (OrderUnitSpace C) where
  norm v := C.orderUnitNorm ((equiv C).symm v)
  dist_self v := by simp [C.orderUnitNorm_eq_zero_iff]
  dist_comm u v := by
    change C.orderUnitNorm (-(equiv C).symm u + (equiv C).symm v) =
      C.orderUnitNorm (-(equiv C).symm v + (equiv C).symm u)
    rw [← sub_eq_neg_add, ← sub_eq_neg_add, ← neg_sub]
    exact C.orderUnitNorm_neg _
  dist_triangle u v w := by
    change C.orderUnitNorm (-(equiv C).symm u + (equiv C).symm w) ≤
      C.orderUnitNorm (-(equiv C).symm u + (equiv C).symm v) +
        C.orderUnitNorm (-(equiv C).symm v + (equiv C).symm w)
    rw [← sub_eq_neg_add, ← sub_eq_neg_add, ← sub_eq_neg_add]
    have h := C.orderUnitNorm_add_le ((equiv C).symm v - (equiv C).symm u)
      ((equiv C).symm w - (equiv C).symm v)
    simpa [sub_add_sub_cancel'] using h
  edist_dist u v := by
    exact (ENNReal.ofReal_eq_coe_nnreal (C.orderUnitNorm_nonneg _)).symm
  eq_of_dist_eq_zero {u v} h := by
    change C.orderUnitNorm (-(equiv C).symm u + (equiv C).symm v) = 0 at h
    rw [← sub_eq_neg_add] at h
    have h0 := (C.orderUnitNorm_eq_zero_iff _).mp h
    exact (sub_eq_zero.mp ((equiv C).symm.injective h0)).symm

instance (C : OperatorSystem V) : NormedSpace ℝ (OrderUnitSpace C) where
  norm_smul_le r v := (C.orderUnitNorm_smul r ((equiv C).symm v)).le

theorem norm_def (C : OperatorSystem V) (v : OrderUnitSpace C) :
    ‖v‖ = C.orderUnitNorm ((equiv C).symm v) := rfl

/-- If the order-unit norm unit ball of `C` is compact in `WeakBilin hCD.pairing`, then
`OrderUnitSpace C` is a Banach space (`CompleteSpace`). -/
theorem completeSpace_of_isCompact_orderUnitBall {C : OperatorSystem V} {D : OperatorSystem W}
    (hCD : OperatorSystemDuality C D)
    (hcomp : IsCompact (X := WeakBilin hCD.pairing)
      ((toWeakBilin hCD.pairing) '' {v : V | C.orderUnitNorm v ≤ 1})) :
    CompleteSpace (OrderUnitSpace C) := by
  have : T2Space (WeakBilin hCD.pairing) := hCD.isDualPair.t2Space_left
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨R, hRpos, hR⟩ := hu.isBounded_range.exists_pos_norm_le
  have huR : ∀ n : ℕ, ‖u n‖ ≤ R := fun n ↦ hR (u n) ⟨n, rfl⟩
  let Bw : Set (WeakBilin hCD.pairing) :=
    (toWeakBilin hCD.pairing) '' {v : V | C.orderUnitNorm v ≤ 1}
  let MBw : Set (WeakBilin hCD.pairing) := (fun x : WeakBilin hCD.pairing ↦ R • x) '' Bw
  have hMBw_comp : IsCompact MBw := hcomp.image (continuous_const_smul R)
  have hmem_MBw : ∀ n : ℕ, toWeakBilin hCD.pairing ((equiv C).symm (u n)) ∈ MBw := fun n ↦ by
    refine ⟨toWeakBilin hCD.pairing (R⁻¹ • (equiv C).symm (u n)), ⟨R⁻¹ • (equiv C).symm (u n), ?_,
      rfl⟩, ?_⟩
    · change C.orderUnitNorm (R⁻¹ • (equiv C).symm (u n)) ≤ 1
      rw [C.orderUnitNorm_smul, abs_of_pos (inv_pos.mpr hRpos), inv_mul_le_iff₀ hRpos, mul_one]
      exact huR n
    · change R • toWeakBilin hCD.pairing (R⁻¹ • (equiv C).symm (u n)) = _
      rw [← map_smul, smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul]
  have hle_MBw : Filter.map (fun n ↦ toWeakBilin hCD.pairing ((equiv C).symm (u n))) Filter.atTop ≤
      Filter.principal MBw :=
    Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall hmem_MBw))
  obtain ⟨xw, -, hxcl⟩ := hMBw_comp.exists_clusterPt hle_MBw
  have : NeBot (𝓝 xw ⊓ Filter.map (fun m ↦ toWeakBilin hCD.pairing ((equiv C).symm (u m)))
      Filter.atTop) := hxcl
  refine ⟨equiv C ((toWeakBilin hCD.pairing).symm xw), ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  let S_n : Set (WeakBilin hCD.pairing) :=
    (fun z : WeakBilin hCD.pairing ↦
      toWeakBilin hCD.pairing ((equiv C).symm (u n)) + (ε / 2) • z) '' Bw
  have hSn_comp : IsCompact S_n :=
    hcomp.image (continuous_const.add (continuous_const_smul (ε / 2)))
  have hSn_closed : IsClosed S_n := hSn_comp.isClosed
  have hfreq : ∀ᶠ m in atTop,
      toWeakBilin hCD.pairing ((equiv C).symm (u m)) ∈ S_n := by
    rw [eventually_atTop]
    refine ⟨N, fun m hm ↦ ?_⟩
    have hdist : ‖u m - u n‖ ≤ ε / 2 := (dist_eq_norm (u m) (u n) ▸ hN m hm n hn).le
    refine ⟨toWeakBilin hCD.pairing ((ε / 2)⁻¹ • ((equiv C).symm (u m) - (equiv C).symm (u n))),
      ⟨_, ?_, rfl⟩, ?_⟩
    · change C.orderUnitNorm ((ε / 2)⁻¹ • ((equiv C).symm (u m) - (equiv C).symm (u n))) ≤ 1
      rw [C.orderUnitNorm_smul, abs_of_pos (inv_pos.mpr (half_pos hε)),
        inv_mul_le_iff₀ (half_pos hε), mul_one]
      exact hdist
    · change toWeakBilin hCD.pairing ((equiv C).symm (u n)) +
        (ε / 2) • toWeakBilin hCD.pairing
          ((ε / 2)⁻¹ • ((equiv C).symm (u m) - (equiv C).symm (u n))) = _
      rw [← map_smul, ← map_add, smul_smul, mul_inv_cancel₀ (half_pos hε).ne', one_smul,
        add_sub_cancel]
  have hxw_mem : xw ∈ S_n :=
    isClosed_iff_clusterPt.mp hSn_closed xw (hxcl.mono (Filter.le_principal_iff.mpr hfreq))
  rcases hxw_mem with ⟨zw, ⟨z, hz, rfl⟩, hzxw⟩
  have hveq : (toWeakBilin hCD.pairing).symm xw =
      (equiv C).symm (u n) + (ε / 2) • z :=
    hzxw.symm
  rw [dist_eq_norm, norm_def]
  change C.orderUnitNorm ((equiv C).symm (u n) - (toWeakBilin hCD.pairing).symm xw) < ε
  rw [hveq, sub_add_cancel_left, C.orderUnitNorm_neg, C.orderUnitNorm_smul,
    abs_of_pos (half_pos hε)]
  calc (ε / 2) * C.orderUnitNorm z
      ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hz (half_pos hε).le
    _ < ε := by linarith

end OrderUnitSpace

end OrderUnitNormSpace

section WeakToNormFiniteDim

/-- **Lemma 4.4**: if `(V, W, B)` is a dual pair and `ρ : V →ₗ[ℝ] selfAdjoint (H →L[ℂ] H)` is
continuous from `WeakBilin B` to the operator norm topology on `selfAdjoint (H →L[ℂ] H)`, then
`ρ` has finite-dimensional range. -/
theorem finiteDimensional_range_of_weak_to_norm_continuous
    {V W H : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B)
    (ρ : V →ₗ[ℝ] selfAdjoint (H →L[ℂ] H))
    (hρ : Continuous (ρ ∘ (toWeakBilin B).symm)) :
    FiniteDimensional ℝ (LinearMap.range ρ) := by
  let ρw : WeakBilin B →ₗ[ℝ] (H →L[ℂ] H) :=
    { toFun := fun v ↦ (ρ ((toWeakBilin B).symm v) : H →L[ℂ] H)
      map_add' := fun u v ↦ by simp [map_add, AddSubgroup.coe_add]
      map_smul' := fun r v ↦ by simp [map_smul, selfAdjoint.val_smul] }
  have hρw : Continuous ρw := continuous_subtype_val.comp hρ
  let p : W → Seminorm ℝ (WeakBilin B) := LinearMap.toSeminormFamily B
  have hbound : ∃ (s : Finset W) (C : ℝ≥0),
      (normSeminorm ℝ (H →L[ℂ] H)).comp ρw ≤ C • (s.sup p) := by
    obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous B.weakBilin_withSeminorms
      ((normSeminorm ℝ (H →L[ℂ] H)).comp ρw) hρw.norm
    exact ⟨s, C, hC⟩
  obtain ⟨s, C, hC⟩ := hbound
  let Φ : V →ₗ[ℝ] (s → ℝ) :=
    { toFun := fun v w ↦ (LinearMap.rightDualEquiv B hB.2 w.1) (toWeakBilin B v)
      map_add' := fun u v ↦ funext fun w ↦ by simp [map_add]
      map_smul' := fun r v ↦ funext fun w ↦ by simp [map_smul] }
  have hker : LinearMap.ker Φ ≤ LinearMap.ker ρ := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hsup : (Finset.sup s p) (toWeakBilin B v) = 0 := by
      rw [Seminorm.finset_sup_apply]
      refine NNReal.coe_eq_zero.mpr (le_antisymm (Finset.sup_le fun w hw ↦ ?_) bot_le)
      have hvw : B v w = 0 := congrFun hv ⟨w, hw⟩
      refine le_of_eq (Subtype.ext ?_)
      change (B.toSeminormFamily w) ((toWeakBilin B).symm (toWeakBilin B v)) = 0
      simp [LinearMap.toSeminormFamily_apply, hvw]
    have hnorm : ((normSeminorm ℝ (H →L[ℂ] H)).comp ρw) (toWeakBilin B v) ≤
        (C • (Finset.sup s p)) (toWeakBilin B v) := hC (toWeakBilin B v)
    change ‖(ρ v : H →L[ℂ] H)‖ ≤ (C : ℝ) * (Finset.sup s p) (toWeakBilin B v) at hnorm
    rw [hsup, mul_zero] at hnorm
    exact Subtype.ext (norm_le_zero_iff.mp hnorm)
  have hfinQ : FiniteDimensional ℝ (V ⧸ LinearMap.ker Φ) :=
    Φ.quotKerEquivRange.symm.finiteDimensional
  let desc : (V ⧸ LinearMap.ker Φ) →ₗ[ℝ] selfAdjoint (H →L[ℂ] H) :=
    (LinearMap.ker Φ).liftQ ρ hker
  have hrange : LinearMap.range ρ = LinearMap.range desc := by
    ext y
    simp only [LinearMap.mem_range, desc]
    exact ⟨by rintro ⟨v, rfl⟩; exact ⟨(LinearMap.ker Φ).mkQ v, rfl⟩,
      by rintro ⟨q, rfl⟩; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q; exact ⟨v, rfl⟩⟩
  rw [hrange]
  exact LinearMap.finiteDimensional_range desc

/-- **Lemma 4.4 (injective case)**: if `(V, W, B)` is a dual pair and
`ρ : V →ₗ[ℝ] selfAdjoint (H →L[ℂ] H)` is injective and continuous from `WeakBilin B` to the
operator norm topology, then `V` is finite-dimensional. -/
theorem finiteDimensional_of_weak_to_norm_continuous_injective
    {V W H : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B)
    (ρ : V →ₗ[ℝ] selfAdjoint (H →L[ℂ] H))
    (hρ : Continuous (ρ ∘ (toWeakBilin B).symm))
    (hinj : Function.Injective ρ) :
    FiniteDimensional ℝ V := by
  have : FiniteDimensional ℝ (LinearMap.range ρ) :=
    finiteDimensional_range_of_weak_to_norm_continuous hB ρ hρ
  exact (LinearEquiv.ofInjective ρ hinj).symm.finiteDimensional

end WeakToNormFiniteDim

section MatrixAndLpOperatorSystems

open scoped ComplexOrder Matrix.Norms.L2Operator

/-- Kronecker product map identifying `HerSpace n (HerMat k)` with Hermitian block matrices in
`Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ`. -/
def kronToMatrix (n k : ℕ) :
    HerSpace n (HerMat k) →ₗ[ℝ] Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ :=
  TensorProduct.lift
    { toFun := fun A ↦
        { toFun := fun B ↦ (A : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (B : Matrix (Fin k) (Fin k) ℂ)
          map_add' := fun B₁ B₂ ↦ by
            simp [AddSubgroup.coe_add, Matrix.kronecker_add]
          map_smul' := fun r B ↦ by
            ext ⟨p, q⟩
            simp [selfAdjoint.val_smul, Complex.real_smul]
            ring }
      map_add' := fun A₁ A₂ ↦ LinearMap.ext fun B ↦ by
        simp [AddSubgroup.coe_add, Matrix.add_kronecker]
      map_smul' := fun r A ↦ LinearMap.ext fun B ↦ by
        ext ⟨p, q⟩
        simp [selfAdjoint.val_smul, Complex.real_smul]
        ring }

@[simp, grind =] theorem kronToMatrix_tmul (n k : ℕ) (A : HerMat n) (B : HerMat k) :
    kronToMatrix n k (A ⊗ₜ[ℝ] B) =
      (A : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (B : Matrix (Fin k) (Fin k) ℂ) := rfl

theorem kronToMatrix_isHermitian (n k : ℕ) (a : HerSpace n (HerMat k)) :
    (kronToMatrix n k a).IsHermitian := by
  induction a using TensorProduct.inductionOn with
  | tmul A B =>
    ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
    have hA : star ((A : Matrix (Fin n) (Fin n) ℂ) p₂ p₁) =
        (A : Matrix (Fin n) (Fin n) ℂ) p₁ p₂ :=
      congrFun (congrFun A.2.star_eq p₁) p₂
    have hB : star ((B : Matrix (Fin k) (Fin k) ℂ) q₂ q₁) =
        (B : Matrix (Fin k) (Fin k) ℂ) q₁ q₂ :=
      congrFun (congrFun B.2.star_eq q₁) q₂
    simp [conjTranspose_apply, star_mul, mul_comm, hA, hB]
  | add a₁ a₂ ha₁ ha₂ =>
    rw [map_add]
    exact ha₁.add ha₂

private theorem herSpace_eq_zero_of_all_coord {U : Type*} [AddCommGroup U] [Module ℝ U]
    (n : ℕ) (a : HerSpace n U)
    (h : ∀ φ : HerMat n →ₗ[ℝ] ℝ, TensorProduct.lid ℝ U (LinearMap.rTensor U φ a) = 0) :
    a = 0 := by
  have : FiniteDimensional ℝ (HerMat n) := finiteDimensional_herMat n
  let eH := Module.Basis.ofVectorSpace ℝ (HerMat n)
  have hdecomp : ∀ z : HerSpace n U,
      z = ∑ α, eH α ⊗ₜ[ℝ] TensorProduct.lid ℝ U (LinearMap.rTensor U (eH.coord α) z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul A u =>
      have hA : A = ∑ α, eH.repr A α • eH α := (eH.sum_repr A).symm
      conv_lhs => rw [hA, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp [TensorProduct.smul_tmul]
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
      rw [← hz₁, ← hz₂]
  rw [hdecomp a]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [h (eH.coord α), TensorProduct.tmul_zero]

theorem kronToMatrix_injective (n k : ℕ) : Function.Injective (kronToMatrix n k) := by
  have : FiniteDimensional ℝ (HerMat n) := finiteDimensional_herMat n
  rw [injective_iff_map_eq_zero]
  intro a ha
  refine herSpace_eq_zero_of_all_coord n a fun φ ↦ ?_
  let B₀ : HerMat n := (dualEquiv_of_isDualPair (isDualPair_herTracePairing n)).symm φ
  refine (isDualPair_herTracePairing k).2 _ fun C ↦ ?_
  let ψ : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦
        (∑ p₁ : Fin n, ∑ p₂ : Fin n, ∑ q₁ : Fin k, ∑ q₂ : Fin k,
          (B₀ : Matrix (Fin n) (Fin n) ℂ) p₁ p₂ *
            (C : Matrix (Fin k) (Fin k) ℂ) q₁ q₂ * M (p₂, q₂) (p₁, q₁)).re
      map_add' := fun M₁ M₂ ↦ by simp [mul_add, Finset.sum_add_distrib, Complex.add_re]
      map_smul' := fun r M ↦ by
        have hmul :
            (∑ p₁ : Fin n, ∑ p₂ : Fin n, ∑ q₁ : Fin k, ∑ q₂ : Fin k,
              (B₀ : Matrix (Fin n) (Fin n) ℂ) p₁ p₂ *
                (C : Matrix (Fin k) (Fin k) ℂ) q₁ q₂ *
                ((r : ℂ) * M (p₂, q₂) (p₁, q₁))) =
            (r : ℂ) *
              (∑ p₁ : Fin n, ∑ p₂ : Fin n, ∑ q₁ : Fin k, ∑ q₂ : Fin k,
                (B₀ : Matrix (Fin n) (Fin n) ℂ) p₁ p₂ *
                  (C : Matrix (Fin k) (Fin k) ℂ) q₁ q₂ * M (p₂, q₂) (p₁, q₁)) := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        simp only [Matrix.smul_apply, Complex.real_smul, RingHom.id_apply, smul_eq_mul, hmul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] }
  have hψ : ∀ z : HerSpace n (HerMat k),
      ψ (kronToMatrix n k z) =
        herTracePairing k C
          (TensorProduct.lid ℝ (HerMat k) (LinearMap.rTensor (HerMat k) φ z)) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul A B =>
      have hbA : herTracePairing n B₀ A = φ A := by
        rw [herTracePairing_symm]
        simpa [B₀] using (dualEquiv_of_isDualPair_apply (isDualPair_herTracePairing n) B₀ A).symm
      have hsum :
          (∑ p₁ : Fin n, ∑ p₂ : Fin n, ∑ q₁ : Fin k, ∑ q₂ : Fin k,
            (B₀ : Matrix (Fin n) (Fin n) ℂ) p₁ p₂ *
              (C : Matrix (Fin k) (Fin k) ℂ) q₁ q₂ *
              ((A : Matrix (Fin n) (Fin n) ℂ) p₂ p₁ *
                (B : Matrix (Fin k) (Fin k) ℂ) q₂ q₁)) =
          (∑ p₁ : Fin n, ∑ p₂ : Fin n,
            (B₀ : Matrix (Fin n) (Fin n) ℂ) p₁ p₂ *
              (A : Matrix (Fin n) (Fin n) ℂ) p₂ p₁) *
          (∑ q₁ : Fin k, ∑ q₂ : Fin k,
            (C : Matrix (Fin k) (Fin k) ℂ) q₁ q₂ *
              (B : Matrix (Fin k) (Fin k) ℂ) q₂ q₁) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
        refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ by ring
      have him : (∑ p₁ : Fin n, ∑ p₂ : Fin n,
          (B₀ : Matrix (Fin n) (Fin n) ℂ) p₁ p₂ *
            (A : Matrix (Fin n) (Fin n) ℂ) p₂ p₁).im = 0 := by
        have htr : (∑ p₁ : Fin n, ∑ p₂ : Fin n,
            (B₀ : Matrix (Fin n) (Fin n) ℂ) p₁ p₂ *
              (A : Matrix (Fin n) (Fin n) ℂ) p₂ p₁) =
            Matrix.trace ((B₀ : Matrix (Fin n) (Fin n) ℂ) *
              (A : Matrix (Fin n) (Fin n) ℂ)) := by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        rw [htr, ← Complex.conj_eq_iff_im, ← RCLike.star_def, ← Matrix.trace_conjTranspose,
          conjTranspose_mul]
        have h1 : (B₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ = (B₀ : Matrix (Fin n) (Fin n) ℂ) := by
          rw [← Matrix.star_eq_conjTranspose]; exact B₀.2.star_eq
        have h2 : (A : Matrix (Fin n) (Fin n) ℂ)ᴴ = (A : Matrix (Fin n) (Fin n) ℂ) := by
          rw [← Matrix.star_eq_conjTranspose]; exact A.2.star_eq
        rw [h1, h2, Matrix.trace_mul_comm]
      have hre : (∑ p₁ : Fin n, ∑ p₂ : Fin n,
          (B₀ : Matrix (Fin n) (Fin n) ℂ) p₁ p₂ *
            (A : Matrix (Fin n) (Fin n) ℂ) p₂ p₁).re = φ A := by
        simpa [herTracePairing_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] using hbA
      simp only [kronToMatrix_tmul, ψ, LinearMap.coe_mk, AddHom.coe_mk, kronecker_apply,
        LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, smul_eq_mul, hsum,
        Complex.mul_re, him, zero_mul, sub_zero, hre, herTracePairing_apply, Matrix.trace,
        Matrix.diag_apply, Matrix.mul_apply]
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  rw [← hψ a, ha, map_zero]

theorem kronToMatrix_conjHerSpace {n₁ n₂ : ℕ} (k : ℕ) (x : Matrix (Fin n₁) (Fin n₂) ℂ)
    (a : HerSpace n₁ (HerMat k)) :
    kronToMatrix n₂ k (conjHerSpace (HerMat k) x a) =
      (x ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ * kronToMatrix n₁ k a *
        (x ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) := by
  induction a using TensorProduct.inductionOn with
  | tmul A B =>
    simp only [conjHerSpace_tmul, kronToMatrix_tmul, coe_conjHerMat]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  | add a₁ a₂ ha₁ ha₂ =>
    simp only [map_add, ha₁, ha₂, Matrix.mul_add, Matrix.add_mul]

/-- Any Hermitian matrix `M` satisfies `(‖M‖ • 1 + M).PosSemidef` and `(‖M‖ • 1 - M).PosSemidef`. -/
theorem posSemidef_norm_smul_one_add_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    (‖M‖ • (1 : Matrix ι ι ℂ) + M).PosSemidef ∧ (‖M‖ • (1 : Matrix ι ι ℂ) - M).PosSemidef := by
  have heig : ∀ j : ι, |hM.eigenvalues j| ≤ ‖M‖ := fun j ↦ by
    let v : EuclideanSpace ℂ ι := hM.eigenvectorBasis j
    have hv_norm : ‖v‖ = 1 := hM.eigenvectorBasis.orthonormal.1 j
    have hmul : (EuclideanSpace.equiv ι ℂ).symm (M *ᵥ v) =
        (hM.eigenvalues j : ℂ) • v := by
      ext i
      have h := congrFun (hM.mulVec_eigenvectorBasis j) i
      simpa [v, RCLike.real_smul_eq_coe_smul] using h
    have hbound := Matrix.l2_opNorm_mulVec M v
    rw [hmul, norm_smul, Complex.norm_real, Real.norm_eq_abs, hv_norm, mul_one] at hbound
    simpa using hbound
  let U : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ)
  have hspec : M = U * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hM.spectral_theorem
  have hU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hM.eigenvectorUnitary
  refine ⟨?_, ?_⟩
  · have heq : ‖M‖ • (U * Uᴴ) + U * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * Uᴴ =
        U * Matrix.diagonal (fun j ↦ ((‖M‖ + hM.eigenvalues j : ℝ) : ℂ)) * Uᴴ := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Complex.real_smul, Complex.ofReal_add, mul_ite, mul_zero, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hU, ← hspec] at heq
    rw [heq]
    refine (Matrix.PosSemidef.diagonal fun j ↦ ?_).mul_mul_conjTranspose_same U
    change (0 : ℂ) ≤ _
    rw [Complex.nonneg_iff]
    refine ⟨?_, by simp⟩
    have := (abs_le.mp (heig j)).1
    simp only [Complex.ofReal_re]
    linarith
  · have heq : ‖M‖ • (U * Uᴴ) - U * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * Uᴴ =
        U * Matrix.diagonal (fun j ↦ ((‖M‖ - hM.eigenvalues j : ℝ) : ℂ)) * Uᴴ := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Complex.real_smul, Complex.ofReal_sub, mul_ite, mul_zero, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hU, ← hspec] at heq
    rw [heq]
    refine (Matrix.PosSemidef.diagonal fun j ↦ ?_).mul_mul_conjTranspose_same U
    change (0 : ℂ) ≤ _
    rw [Complex.nonneg_iff]
    refine ⟨?_, by simp⟩
    have := (abs_le.mp (heig j)).2
    simp only [Complex.ofReal_re]
    linarith

/-- Converse operator-norm bound: if `(r • 1 ± M).PosSemidef` for `0 ≤ r`, then `‖M‖ ≤ r`. -/
theorem norm_le_of_posSemidef_smul_one_add_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {r : ℝ} (hr : 0 ≤ r)
    (hadd : (r • (1 : Matrix ι ι ℂ) + M).PosSemidef)
    (hsub : (r • (1 : Matrix ι ι ℂ) - M).PosSemidef) : ‖M‖ ≤ r := by
  let U : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ)
  have hdiag : Uᴴ * M * U = Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) := by
    simpa [U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using
      hM.conjStarAlgAut_star_eigenvectorUnitary
  have hUstar : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hdiag_add : (Matrix.diagonal (fun j ↦ ((r + hM.eigenvalues j : ℝ) : ℂ))).PosSemidef := by
    have heq : Matrix.diagonal (fun j ↦ ((r + hM.eigenvalues j : ℝ) : ℂ)) =
        Uᴴ * (r • (1 : Matrix ι ι ℂ) + M) * U := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hUstar, hdiag]
      ext i j
      by_cases hij : i = j <;> simp [hij, Complex.real_smul, Complex.ofReal_add]
    rw [heq]
    exact hadd.conjTranspose_mul_mul_same U
  have hdiag_sub : (Matrix.diagonal (fun j ↦ ((r - hM.eigenvalues j : ℝ) : ℂ))).PosSemidef := by
    have heq : Matrix.diagonal (fun j ↦ ((r - hM.eigenvalues j : ℝ) : ℂ)) =
        Uᴴ * (r • (1 : Matrix ι ι ℂ) - M) * U := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hUstar, hdiag]
      ext i j
      by_cases hij : i = j <;> simp [hij, Complex.real_smul, Complex.ofReal_sub]
    rw [heq]
    exact hsub.conjTranspose_mul_mul_same U
  have heig : ∀ j : ι, |hM.eigenvalues j| ≤ r := fun j ↦ by
    have h1 := hdiag_add.diag_nonneg (i := j)
    have h2 := hdiag_sub.diag_nonneg (i := j)
    simp only [Matrix.diagonal_apply_eq, Complex.nonneg_iff, Complex.ofReal_re] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hspec : M = U * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hM.spectral_theorem
  have hUnorm : ‖U‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) U).opNorm_le_bound zero_le_one fun x ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have h1 : ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) U x,
        Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) U x⟫_ℂ = ⟪x, x⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)),
        ← mul_apply_eq_comp, ← map_mul,
        Unitary.coe_star_mul_self hM.eigenvectorUnitary, map_one,
        one_apply_eq_self]
    have h2 := congrArg Complex.re h1
    simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      Complex.ofReal_re] at h2
    exact h2.le
  have hUstarnorm : ‖Uᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact hUnorm
  rw [hspec]
  calc ‖U * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * Uᴴ‖
      ≤ ‖U * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues)‖ * ‖Uᴴ‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖U‖ * ‖Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues)‖) * ‖Uᴴ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖RCLike.ofReal ∘ hM.eigenvalues‖) * 1 := by
        rw [Matrix.l2_opNorm_diagonal]; gcongr; positivity
    _ ≤ r := by
        rw [one_mul, mul_one, pi_norm_le_iff_of_nonneg hr]
        intro j; simpa using heig j

/-- Submultiplicativity of the L2 operator norm under Kronecker products. -/
theorem norm_kronecker_le {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin k) (Fin k) ℂ) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  have h1 : ‖A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)‖ ≤ ‖A‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n × Fin k)
      (A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))).opNorm_le_bound (norm_nonneg A) fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))]
    simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, mul_pow]
    have hrow : ∀ q : Fin k,
        ∑ p : Fin n, ‖((A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ x.ofLp) (p, q)‖ ^ 2 ≤
          ‖A‖ ^ 2 * ∑ p : Fin n, ‖x.ofLp (p, q)‖ ^ 2 := fun q ↦ by
      let yq : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun p : Fin n ↦ x.ofLp (p, q))
      have hvec : ∀ p : Fin n,
          ((A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ x.ofLp) (p, q) =
            ((EuclideanSpace.equiv (Fin n) ℂ).symm (A *ᵥ yq)).ofLp p := fun p ↦ by
        simp [mulVec, dotProduct, Matrix.one_apply, Fintype.sum_prod_type, yq]
      simp_rw [hvec]
      have hsq := (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (norm_nonneg A) (norm_nonneg yq))).mpr (Matrix.l2_opNorm_mulVec A yq)
      simpa [EuclideanSpace.norm_sq_eq, yq, mul_pow] using hsq
    calc ∑ pq : Fin n × Fin k, ‖((A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ x.ofLp) pq‖ ^ 2
        = ∑ q : Fin k, ∑ p : Fin n,
            ‖((A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ x.ofLp) (p, q)‖ ^ 2 := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
      _ ≤ ∑ q : Fin k, ‖A‖ ^ 2 * ∑ p : Fin n, ‖x.ofLp (p, q)‖ ^ 2 :=
          Finset.sum_le_sum fun q _ ↦ hrow q
      _ = ‖A‖ ^ 2 * ∑ pq : Fin n × Fin k, ‖x.ofLp pq‖ ^ 2 := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
  have h2 : ‖(1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ B‖ ≤ ‖B‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n × Fin k)
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ B)).opNorm_le_bound (norm_nonneg B) fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg B) (norm_nonneg x))]
    simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, mul_pow]
    have hcol : ∀ p : Fin n,
        ∑ q : Fin k, ‖(((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ B) *ᵥ x.ofLp) (p, q)‖ ^ 2 ≤
          ‖B‖ ^ 2 * ∑ q : Fin k, ‖x.ofLp (p, q)‖ ^ 2 := fun p ↦ by
      let xp : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 (fun q : Fin k ↦ x.ofLp (p, q))
      have hvec : ∀ q : Fin k,
          (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ B) *ᵥ x.ofLp) (p, q) =
            ((EuclideanSpace.equiv (Fin k) ℂ).symm (B *ᵥ xp)).ofLp q := fun q ↦ by
        simp [mulVec, dotProduct, Matrix.one_apply, Fintype.sum_prod_type, xp]
      simp_rw [hvec]
      have hsq := (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (norm_nonneg B) (norm_nonneg xp))).mpr (Matrix.l2_opNorm_mulVec B xp)
      simpa [EuclideanSpace.norm_sq_eq, xp, mul_pow] using hsq
    calc ∑ pq : Fin n × Fin k, ‖(((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ B) *ᵥ x.ofLp) pq‖ ^ 2
        = ∑ p : Fin n, ∑ q : Fin k,
            ‖(((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ B) *ᵥ x.ofLp) (p, q)‖ ^ 2 :=
          Fintype.sum_prod_type _
      _ ≤ ∑ p : Fin n, ‖B‖ ^ 2 * ∑ q : Fin k, ‖x.ofLp (p, q)‖ ^ 2 :=
          Finset.sum_le_sum fun p _ ↦ hcol p
      _ = ‖B‖ ^ 2 * ∑ pq : Fin n × Fin k, ‖x.ofLp pq‖ ^ 2 := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type]
  have hmul : A ⊗ₖ B =
      (A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hmul]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _))

/-- Canonical operator system structure on `HerMat k = selfAdjoint (Matrix (Fin k) (Fin k) ℂ)`. -/
def herMatOperatorSystem (k : ℕ) : OperatorSystem (HerMat k) :=
  let coneN (n : ℕ) : PointedCone ℝ (HerSpace n (HerMat k)) :=
    { carrier := {a : HerSpace n (HerMat k) | (kronToMatrix n k a).PosSemidef}
      zero_mem' := by simp [Matrix.PosSemidef.zero]
      add_mem' := fun ha hb ↦ by
        change (kronToMatrix n k (_ + _)).PosSemidef; rw [map_add]; exact ha.add hb
      smul_mem' := fun r a ha ↦ by
        change (kronToMatrix n k ((r : ℝ) • a)).PosSemidef; rw [map_smul]; exact ha.smul r.2 }
  { cone := coneN
    unit := (1 : HerMat k)
    aous := fun n ↦
      { cone := coneN n
        unit := herUnit n (1 : HerMat k)
        unit_mem := by
          change (kronToMatrix n k ((1 : HerMat n) ⊗ₜ[ℝ] (1 : HerMat k))).PosSemidef
          rw [kronToMatrix_tmul, selfAdjoint.val_one, selfAdjoint.val_one, Matrix.one_kronecker_one]
          exact Matrix.PosSemidef.one
        salient := fun a ha hnega ↦ by
          apply kronToMatrix_injective n k; rw [map_zero]
          have h1 : (0 : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ) ≤ kronToMatrix n k a := ha.nonneg
          have h2 : kronToMatrix n k a ≤ 0 := by
            change (kronToMatrix n k (-a)).PosSemidef at hnega
            rw [map_neg] at hnega
            simpa [Matrix.le_iff] using hnega.nonneg
          exact le_antisymm h2 h1
        orderUnit := fun a ↦ by
          let M := kronToMatrix n k a
          refine ⟨‖M‖ + 1, add_pos_of_nonneg_of_pos (norm_nonneg M) zero_lt_one, ?_⟩
          change (kronToMatrix n k ((‖M‖ + 1) • herUnit n (1 : HerMat k) + a)).PosSemidef
          rw [map_add, map_smul, herUnit_def, kronToMatrix_tmul, selfAdjoint.val_one,
            selfAdjoint.val_one, Matrix.one_kronecker_one, add_smul, one_smul, add_right_comm]
          exact (posSemidef_norm_smul_one_add_sub (kronToMatrix_isHermitian n k a)).1.add
            Matrix.PosSemidef.one
        archimedean := fun a ha ↦ by
          change (kronToMatrix n k a).PosSemidef
          let M := kronToMatrix n k a
          have hseq : ∀ m : ℕ, ((1 / ((m : ℝ) + 1)) •
              (1 : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ) + M).PosSemidef := fun m ↦ by
            have hm := ha (1 / ((m : ℝ) + 1)) (by positivity)
            change (kronToMatrix n k
              ((1 / ((m : ℝ) + 1)) • herUnit n (1 : HerMat k) + a)).PosSemidef at hm
            rwa [map_add, map_smul, herUnit_def, kronToMatrix_tmul, selfAdjoint.val_one,
              selfAdjoint.val_one, Matrix.one_kronecker_one] at hm
          have htend : Tendsto (fun m : ℕ ↦
              (1 / ((m : ℝ) + 1)) • (1 : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ) + M)
              atTop (𝓝 ((0 : ℝ) • (1 : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ) + M)) :=
            Tendsto.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul tendsto_const_nhds)
              tendsto_const_nhds
          rw [zero_smul, zero_add] at htend
          exact isClosed_setOfPred_posSemidef.mem_of_tendsto htend (Eventually.of_forall hseq) }
    aous_cone := fun _ ↦ rfl
    aous_unit := fun _ ↦ rfl
    conj_mem := fun {m n} x {a} ha ↦ by
      change (kronToMatrix n k (conjHerSpace (HerMat k) x a)).PosSemidef
      rw [kronToMatrix_conjHerSpace]
      exact ha.conjTranspose_mul_mul_same _ }

theorem herMatOperatorSystem_orderUnitNorm (k : ℕ) (B : HerMat k) :
    (herMatOperatorSystem k).orderUnitNorm B = ‖B‖ := by
  have h1B : kronToMatrix 1 k (herSpaceOneEquiv (HerMat k) B) =
      (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ (B : Matrix (Fin k) (Fin k) ℂ) := rfl
  have hnorm1B : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ (B : Matrix (Fin k) (Fin k) ℂ)‖ = ‖B‖ := by
    refine le_antisymm ?_ ?_
    · calc ‖(1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ (B : Matrix (Fin k) (Fin k) ℂ)‖
          ≤ ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ * ‖(B : Matrix (Fin k) (Fin k) ℂ)‖ :=
            norm_kronecker_le _ _
        _ ≤ 1 * ‖B‖ := by
            refine mul_le_mul ?_ le_rfl (norm_nonneg _) zero_le_one
            rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
            exact ContinuousLinearMap.norm_id_le
        _ = ‖B‖ := one_mul _
    · rw [← Matrix.l2_opNorm_toEuclideanCLM]
      refine (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin k)
        (B : Matrix (Fin k) (Fin k) ℂ)).opNorm_le_bound (norm_nonneg _) fun y ↦ ?_
      let xy : EuclideanSpace ℂ (Fin 1 × Fin k) :=
        WithLp.toLp 2 (fun pq : Fin 1 × Fin k ↦ y.ofLp pq.2)
      have hxy_norm : ‖xy‖ = ‖y‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
        simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, xy]
      have hvec : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin k)
          (B : Matrix (Fin k) (Fin k) ℂ) y‖ =
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 1 × Fin k)
            ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ (B : Matrix (Fin k) (Fin k) ℂ)) xy‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
        simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, mulVec, dotProduct,
          Matrix.one_apply, xy]
      rw [hvec, ← hxy_norm]
      exact Matrix.l2_opNorm_mulVec _ xy
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hr : 0 < ‖B‖ + ε := add_pos_of_nonneg_of_pos (norm_nonneg B) hε
    have hpos := posSemidef_norm_smul_one_add_sub
      (kronToMatrix_isHermitian 1 k (herSpaceOneEquiv (HerMat k) B))
    rw [h1B, hnorm1B] at hpos
    refine orderUnitNorm_le ((herMatOperatorSystem k).aous 1) hr ?_ ?_
    · dsimp [herMatOperatorSystem]
      change (kronToMatrix 1 k
        ((‖B‖ + ε) • herUnit 1 (1 : HerMat k) + herSpaceOneEquiv (HerMat k) B)).PosSemidef
      rw [map_add, map_smul, herUnit_def, kronToMatrix_tmul, selfAdjoint.val_one,
        selfAdjoint.val_one, Matrix.one_kronecker_one, h1B, add_smul, add_right_comm]
      exact hpos.1.add (Matrix.PosSemidef.one.smul hε.le)
    · dsimp [herMatOperatorSystem]
      change (kronToMatrix 1 k
        ((‖B‖ + ε) • herUnit 1 (1 : HerMat k) - herSpaceOneEquiv (HerMat k) B)).PosSemidef
      rw [map_sub, map_smul, herUnit_def, kronToMatrix_tmul, selfAdjoint.val_one,
        selfAdjoint.val_one, Matrix.one_kronecker_one, h1B, add_smul, add_sub_right_comm]
      exact hpos.2.add (Matrix.PosSemidef.one.smul hε.le)
  · rw [← hnorm1B]
    refine norm_le_of_posSemidef_smul_one_add_sub
      (kronToMatrix_isHermitian 1 k (herSpaceOneEquiv (HerMat k) B))
      ((herMatOperatorSystem k).orderUnitNorm_nonneg B) ?_ ?_
    · have h1 := orderUnitNorm_smul_unit_add_mem ((herMatOperatorSystem k).aous 1)
        (herSpaceOneEquiv (HerMat k) B)
      dsimp [herMatOperatorSystem] at h1
      change (kronToMatrix 1 k ((herMatOperatorSystem k).orderUnitNorm B •
        herUnit 1 (1 : HerMat k) + herSpaceOneEquiv (HerMat k) B)).PosSemidef at h1
      rwa [map_add, map_smul, herUnit_def, kronToMatrix_tmul, selfAdjoint.val_one,
        selfAdjoint.val_one, Matrix.one_kronecker_one, h1B] at h1
    · have h2 := orderUnitNorm_smul_unit_sub_mem ((herMatOperatorSystem k).aous 1)
        (herSpaceOneEquiv (HerMat k) B)
      dsimp [herMatOperatorSystem] at h2
      change (kronToMatrix 1 k ((herMatOperatorSystem k).orderUnitNorm B •
        herUnit 1 (1 : HerMat k) - herSpaceOneEquiv (HerMat k) B)).PosSemidef at h2
      rwa [map_sub, map_smul, herUnit_def, kronToMatrix_tmul, selfAdjoint.val_one,
        selfAdjoint.val_one, Matrix.one_kronecker_one, h1B] at h2

/-- Coordinate evaluation `lp (fun i : I ↦ HerMat (m i)) ⊤ →ₗ[ℝ] HerMat (m i)`. -/
def lpHerMatEval {I : Type*} (m : I → ℕ) (i : I) :
    lp (fun i : I ↦ HerMat (m i)) ⊤ →ₗ[ℝ] HerMat (m i) :=
  (lp.evalCLM ℝ (fun i : I ↦ HerMat (m i)) ⊤ i).toLinearMap

@[simp, grind =] theorem lpHerMatEval_apply {I : Type*} (m : I → ℕ) (i : I)
    (x : lp (fun i : I ↦ HerMat (m i)) ⊤) :
    lpHerMatEval m i x = x i := rfl

/-- The identity sequence `i ↦ (1 : HerMat (m i))` in `lp (fun i : I ↦ HerMat (m i)) ⊤`. -/
def lpHerMatOne {I : Type*} (m : I → ℕ) : lp (fun i : I ↦ HerMat (m i)) ⊤ :=
  ⟨fun _ ↦ (1 : HerMat _), memℓp_infty ⟨1, by
    rintro _ ⟨i, rfl⟩
    change ‖(1 : Matrix (Fin (m i)) (Fin (m i)) ℂ)‖ ≤ 1
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.norm_id_le⟩⟩

@[simp, grind =] theorem lpHerMatOne_apply {I : Type*} (m : I → ℕ) (i : I) :
    lpHerMatOne m i = (1 : HerMat (m i)) := rfl

private theorem lpHerMat_norm_apply_le {I : Type*} (m : I → ℕ)
    (x : lp (fun i : I ↦ HerMat (m i)) ⊤) (i : I) : ‖x i‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm (by simp) x i

/-- Canonical operator system structure on `lp (fun i : I ↦ HerMat (m i)) ⊤`. -/
def ellInftyHerMatOperatorSystem {I : Type*} (m : I → ℕ) :
    OperatorSystem (lp (fun i : I ↦ HerMat (m i)) ⊤) :=
  let coneN (n : ℕ) : PointedCone ℝ (HerSpace n (lp (fun i : I ↦ HerMat (m i)) ⊤)) :=
    { carrier := {a : HerSpace n (lp (fun i : I ↦ HerMat (m i)) ⊤) |
        ∀ i : I, ampMap n (lpHerMatEval m i) a ∈ (herMatOperatorSystem (m i)).cone n}
      zero_mem' := fun i ↦ by simp
      add_mem' := fun ha hb i ↦ by
        rw [map_add]; exact ((herMatOperatorSystem (m i)).cone n).add_mem (ha i) (hb i)
      smul_mem' := fun r a ha i ↦ by
        change ampMap n (lpHerMatEval m i) ((r : ℝ) • a) ∈ (herMatOperatorSystem (m i)).cone n
        rw [map_smul]; exact ((herMatOperatorSystem (m i)).cone n).smul_mem r.2 (ha i) }
  { cone := coneN
    unit := lpHerMatOne m
    aous := fun n ↦
      { cone := coneN n
        unit := herUnit n (lpHerMatOne m)
        unit_mem := fun i ↦ by
          dsimp [herMatOperatorSystem]
          change (kronToMatrix n (m i) ((1 : HerMat n) ⊗ₜ[ℝ] (1 : HerMat (m i)))).PosSemidef
          rw [kronToMatrix_tmul, selfAdjoint.val_one, selfAdjoint.val_one, Matrix.one_kronecker_one]
          exact Matrix.PosSemidef.one
        salient := fun a ha hnega ↦ by
          refine herSpace_eq_zero_of_all_coord n a fun φ ↦ ?_
          ext i
          have ha' : ampMap n (lpHerMatEval m i) a ∈ ((herMatOperatorSystem (m i)).aous n).cone :=
            by rw [(herMatOperatorSystem (m i)).aous_cone]; exact ha i
          have hnega' : -(ampMap n (lpHerMatEval m i) a) ∈
              ((herMatOperatorSystem (m i)).aous n).cone := by
            rw [(herMatOperatorSystem (m i)).aous_cone, ← map_neg]; exact hnega i
          have hi : ampMap n (lpHerMatEval m i) a = 0 :=
            ((herMatOperatorSystem (m i)).aous n).salient _ ha' hnega'
          have hcomm : ∀ z : HerSpace n (lp (fun i : I ↦ HerMat (m i)) ⊤),
              (TensorProduct.lid ℝ _ (LinearMap.rTensor _ φ z)) i =
                TensorProduct.lid ℝ _ (LinearMap.rTensor _ φ (ampMap n (lpHerMatEval m i) z)) := by
            intro z
            induction z using TensorProduct.inductionOn with
            | tmul A x => simp
            | add z₁ z₂ hz₁ hz₂ =>
              simp only [map_add] at *
              exact congrArg₂ (· + ·) hz₁ hz₂
          rw [hcomm a, hi, map_zero, map_zero]
          rfl
        orderUnit := fun a ↦ by
          have hbound : ∃ R : ℝ, 0 < R ∧ ∀ i : I,
              ‖kronToMatrix n (m i) (ampMap n (lpHerMatEval m i) a)‖ ≤ R := by
            induction a using TensorProduct.inductionOn with
            | tmul A x =>
              refine ⟨‖(A : Matrix (Fin n) (Fin n) ℂ)‖ * ‖x‖ + 1,
                add_pos_of_nonneg_of_pos (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_lt_one,
                fun i ↦ ?_⟩
              simp only [ampMap_tmul, lpHerMatEval_apply, kronToMatrix_tmul]
              calc ‖(A : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ)‖
                  ≤ ‖(A : Matrix (Fin n) (Fin n) ℂ)‖ *
                      ‖(x i : Matrix (Fin (m i)) (Fin (m i)) ℂ)‖ := norm_kronecker_le _ _
                _ ≤ ‖(A : Matrix (Fin n) (Fin n) ℂ)‖ * ‖x‖ :=
                    mul_le_mul_of_nonneg_left (lpHerMat_norm_apply_le m x i) (norm_nonneg _)
                _ ≤ ‖(A : Matrix (Fin n) (Fin n) ℂ)‖ * ‖x‖ + 1 := le_add_of_nonneg_right zero_le_one
            | add a₁ a₂ ih₁ ih₂ =>
              obtain ⟨R₁, hR₁, h1⟩ := ih₁
              obtain ⟨R₂, hR₂, h2⟩ := ih₂
              refine ⟨R₁ + R₂, add_pos hR₁ hR₂, fun i ↦ ?_⟩
              rw [map_add, map_add]; exact (norm_add_le _ _).trans (add_le_add (h1 i) (h2 i))
          obtain ⟨R, hR, hRi⟩ := hbound
          refine ⟨R, hR, fun i ↦ ?_⟩
          dsimp [herMatOperatorSystem]
          change (kronToMatrix n (m i)
            (ampMap n (lpHerMatEval m i) (R • herUnit n (lpHerMatOne m) + a))).PosSemidef
          rw [map_add, map_smul, herUnit_def, ampMap_tmul, lpHerMatEval_apply, lpHerMatOne_apply,
            map_add, map_smul, kronToMatrix_tmul, selfAdjoint.val_one, selfAdjoint.val_one,
            Matrix.one_kronecker_one]
          have hpos := (posSemidef_norm_smul_one_add_sub
            (kronToMatrix_isHermitian n (m i) (ampMap n (lpHerMatEval m i) a))).1
          have hdiff : (R - ‖kronToMatrix n (m i) (ampMap n (lpHerMatEval m i) a)‖) •
              (1 : Matrix (Fin n × Fin (m i)) (Fin n × Fin (m i)) ℂ) +
              (‖kronToMatrix n (m i) (ampMap n (lpHerMatEval m i) a)‖ •
                (1 : Matrix (Fin n × Fin (m i)) (Fin n × Fin (m i)) ℂ) +
                kronToMatrix n (m i) (ampMap n (lpHerMatEval m i) a)) =
              R • (1 : Matrix (Fin n × Fin (m i)) (Fin n × Fin (m i)) ℂ) +
                kronToMatrix n (m i) (ampMap n (lpHerMatEval m i) a) := by
            rw [sub_smul]; abel
          rw [← hdiff]
          exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr (hRi i))).add hpos
        archimedean := fun a ha i ↦ by
          dsimp [herMatOperatorSystem]
          refine ((herMatOperatorSystem (m i)).aous n).archimedean _ fun ε hε ↦ ?_
          have h := ha ε hε i
          rw [map_add, map_smul, herUnit_def, ampMap_tmul, lpHerMatEval_apply, lpHerMatOne_apply]
            at h
          exact h }
    aous_cone := fun _ ↦ rfl
    aous_unit := fun _ ↦ rfl
    conj_mem := fun {m₁ m₂} x {a} ha i ↦ by
      rw [ampMap_conjHerSpace]
      exact (herMatOperatorSystem (m i)).conj_mem x (ha i) }

theorem ellInftyHerMatOperatorSystem_orderUnitNorm {I : Type*} (m : I → ℕ)
    (x : lp (fun i : I ↦ HerMat (m i)) ⊤) :
    (ellInftyHerMatOperatorSystem m).orderUnitNorm x = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hr : 0 < ‖x‖ + ε := add_pos_of_nonneg_of_pos (norm_nonneg x) hε
    refine orderUnitNorm_le ((ellInftyHerMatOperatorSystem m).aous 1) hr ?_ ?_
    · change ∀ i : I, ampMap 1 (lpHerMatEval m i)
        ((‖x‖ + ε) • herUnit 1 (lpHerMatOne m) + herSpaceOneEquiv _ x) ∈
        (herMatOperatorSystem (m i)).cone 1
      intro i
      have hle : (herMatOperatorSystem (m i)).orderUnitNorm (x i) < ‖x‖ + ε := by
        rw [herMatOperatorSystem_orderUnitNorm]
        exact lt_of_le_of_lt (lpHerMat_norm_apply_le m x i) (lt_add_of_pos_right _ hε)
      have h1 := orderUnitNorm_smul_unit_add_mem ((herMatOperatorSystem (m i)).aous 1)
        (herSpaceOneEquiv (HerMat (m i)) (x i))
      dsimp [herMatOperatorSystem] at h1
      have hdiff : ((‖x‖ + ε) - (herMatOperatorSystem (m i)).orderUnitNorm (x i)) •
          herUnit 1 (1 : HerMat (m i)) +
          ((herMatOperatorSystem (m i)).orderUnitNorm (x i) • herUnit 1 (1 : HerMat (m i)) +
            herSpaceOneEquiv (HerMat (m i)) (x i)) ∈ (herMatOperatorSystem (m i)).cone 1 :=
        ((herMatOperatorSystem (m i)).cone 1).add_mem
          (((herMatOperatorSystem (m i)).cone 1).smul_mem (sub_nonneg.mpr hle.le)
            ((herMatOperatorSystem (m i)).aous 1).unit_mem) h1
      have heq : ampMap 1 (lpHerMatEval m i)
          ((‖x‖ + ε) • herUnit 1 (lpHerMatOne m) + herSpaceOneEquiv _ x) =
          ((‖x‖ + ε) - (herMatOperatorSystem (m i)).orderUnitNorm (x i)) •
            herUnit 1 (1 : HerMat (m i)) +
          ((herMatOperatorSystem (m i)).orderUnitNorm (x i) • herUnit 1 (1 : HerMat (m i)) +
            herSpaceOneEquiv (HerMat (m i)) (x i)) := by
        simp only [map_add, map_smul, herUnit_def, herSpaceOneEquiv_apply, ampMap_tmul,
          lpHerMatEval_apply, lpHerMatOne_apply]
        module
      rw [heq]; exact hdiff
    · change ∀ i : I, ampMap 1 (lpHerMatEval m i)
        ((‖x‖ + ε) • herUnit 1 (lpHerMatOne m) - herSpaceOneEquiv _ x) ∈
        (herMatOperatorSystem (m i)).cone 1
      intro i
      have hle : (herMatOperatorSystem (m i)).orderUnitNorm (x i) < ‖x‖ + ε := by
        rw [herMatOperatorSystem_orderUnitNorm]
        exact lt_of_le_of_lt (lpHerMat_norm_apply_le m x i) (lt_add_of_pos_right _ hε)
      have h2 := orderUnitNorm_smul_unit_sub_mem ((herMatOperatorSystem (m i)).aous 1)
        (herSpaceOneEquiv (HerMat (m i)) (x i))
      dsimp [herMatOperatorSystem] at h2
      have hdiff : ((‖x‖ + ε) - (herMatOperatorSystem (m i)).orderUnitNorm (x i)) •
          herUnit 1 (1 : HerMat (m i)) +
          ((herMatOperatorSystem (m i)).orderUnitNorm (x i) • herUnit 1 (1 : HerMat (m i)) -
            herSpaceOneEquiv (HerMat (m i)) (x i)) ∈ (herMatOperatorSystem (m i)).cone 1 :=
        ((herMatOperatorSystem (m i)).cone 1).add_mem
          (((herMatOperatorSystem (m i)).cone 1).smul_mem (sub_nonneg.mpr hle.le)
            ((herMatOperatorSystem (m i)).aous 1).unit_mem) h2
      have heq : ampMap 1 (lpHerMatEval m i)
          ((‖x‖ + ε) • herUnit 1 (lpHerMatOne m) - herSpaceOneEquiv _ x) =
          ((‖x‖ + ε) - (herMatOperatorSystem (m i)).orderUnitNorm (x i)) •
            herUnit 1 (1 : HerMat (m i)) +
          ((herMatOperatorSystem (m i)).orderUnitNorm (x i) • herUnit 1 (1 : HerMat (m i)) -
            herSpaceOneEquiv (HerMat (m i)) (x i)) := by
        simp only [map_sub, map_smul, herUnit_def, herSpaceOneEquiv_apply, ampMap_tmul,
          lpHerMatEval_apply, lpHerMatOne_apply]
        module
      rw [heq]; exact hdiff
  · refine lp.norm_le_of_forall_le ((ellInftyHerMatOperatorSystem m).orderUnitNorm_nonneg x)
      fun i ↦ ?_
    rw [← herMatOperatorSystem_orderUnitNorm]
    refine OperatorSystem.orderUnitNorm_map_le (C₁ := ellInftyHerMatOperatorSystem m)
      (C₂ := herMatOperatorSystem (m i)) (ψ := lpHerMatEval m i) rfl ?_ x
    rintro _ ⟨a, ha, rfl⟩
    exact ha i

end MatrixAndLpOperatorSystems

end Papers.arxiv_2608_16395

