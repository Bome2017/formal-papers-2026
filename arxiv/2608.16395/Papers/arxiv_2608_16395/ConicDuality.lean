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

public import Mathlib.Analysis.Convex.Cone.Closure
public import Mathlib.Analysis.Convex.Cone.Dual
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Geometry.Convex.Cone.Dual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.ContinuousMap.Algebra

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Duality of Real Vector Spaces and Convex Cones

Formalization of Section 2.1 and the cone-duality step of Section 3.4 from Markus Dannemüller
and Tim Netzer, *Operator Systems in Duality*
(`arXiv:2608.16395`):
- Dual pairs `(V, W, B)` separating points on both sides, finite-dimensional canonical
  identification with `Module.Dual ℝ V`, and self-duality of `C(X, ℝ)` under full-support finite
  Borel measures.
- Weak topologies `WeakBilin B` and `WeakBilin B.flip`, continuous linear functionals represented
  by the pairing, and dual/adjoint maps `weakDualMap` of weakly continuous linear maps.
- Dual cones `PointedCone.dual B C`, the bipolar identity `(C^\vee)^\vee = \overline{C}` in the
  weak topology, conic pairings `IsConicPairing`, and positivity equivalence between a weakly
  continuous linear map and its dual map.
- Annihilators `annihilatorSubmodule`, induced subspace/quotient pairings, and conic duality
  `isConicPairing_comap_closure_map` for `B = \iota^{-1}(C)` and
  `E = \overline{\pi(D)}`.

## Main declarations

- `Papers.arxiv_2608_16395.IsDualPair`: separating bilinear pairing between real vector spaces.
- `Papers.arxiv_2608_16395.isDualPair_eval`, `Papers.arxiv_2608_16395.finrank_eq_of_isDualPair`,
  `Papers.arxiv_2608_16395.dualEquiv_of_isDualPair`: algebraic dual and finite-dimensional
  uniqueness.
- `Papers.arxiv_2608_16395.integralPairing`, `Papers.arxiv_2608_16395.isDualPair_integral`:
  `L²(μ)` self-duality on `C(X, ℝ)` for a compact space `X` and full-support finite Borel
  measure `μ`.
- `Papers.arxiv_2608_16395.weakDualMap`, `Papers.arxiv_2608_16395.weakDualMap_spec`,
  `Papers.arxiv_2608_16395.weakDualMap_unique`: adjoint of a weakly continuous linear map.
- `Papers.arxiv_2608_16395.dual_dual_flip_eq_closure`,
  `Papers.arxiv_2608_16395.IsConicPairing`,
  `Papers.arxiv_2608_16395.isConicPairing_iff_isClosed`,
  `Papers.arxiv_2608_16395.map_cone_le_iff_weakDualMap_le`: bipolar theorem, conic pairings,
  and positivity compatibility with dual maps.
- `Papers.arxiv_2608_16395.annihilatorSubmodule`,
  `Papers.arxiv_2608_16395.inducedSubspacePairing`,
  `Papers.arxiv_2608_16395.isDualPair_inducedSubspacePairing`,
  `Papers.arxiv_2608_16395.isConicPairing_comap_closure_map`: subspace/quotient dual pairs and
  conic duality.

## Source correspondence

- `duality.tex`, Section 2.1 (`\label{sec:space}`, lines 185–311)
  and Section 3.4 (`\label{lem:dual}`, lines 571–620).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology

namespace Papers.arxiv_2608_16395

section DualPairs

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Canonical linear equivalence identifying `V` with `WeakBilin B`. -/
def toWeakBilin (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) : V ≃ₗ[ℝ] WeakBilin B := LinearEquiv.refl ℝ V

/-- Definitional unfolding of `toWeakBilin`. -/
theorem toWeakBilin_def (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) : toWeakBilin B = LinearEquiv.refl ℝ V := rfl

@[simp, grind =] theorem toWeakBilin_symm_apply (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (v : V) :
    (toWeakBilin B).symm (toWeakBilin B v) = v := rfl

@[simp, grind =] theorem toWeakBilin_apply_symm (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (v : WeakBilin B) :
    toWeakBilin B ((toWeakBilin B).symm v) = v := rfl

/-- Two real vector spaces `V` and `W` form a *dual pair* under `B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ` when `B`
separates points on both sides. -/
def IsDualPair (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) : Prop :=
  B.SeparatingLeft ∧ B.SeparatingRight

/-- Definitional unfolding of `IsDualPair`. -/
theorem isDualPair_def (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    IsDualPair B = (B.SeparatingLeft ∧ B.SeparatingRight) := rfl

/-- Characterization of `IsDualPair` in terms of `SeparatingLeft` and `SeparatingRight`. -/
@[simp, grind =] theorem isDualPair_iff {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} :
    IsDualPair B ↔ B.SeparatingLeft ∧ B.SeparatingRight := Iff.rfl

/-- Symmetry of dual pairs: `B` is a dual pair iff `B.flip` is a dual pair. -/
theorem IsDualPair.symm {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B) : IsDualPair B.flip :=
  ⟨LinearMap.flip_separatingLeft.mpr hB.2, LinearMap.flip_separatingRight.mpr hB.1⟩

/-- Left injectivity of a dual pairing. -/
theorem IsDualPair.injective_left {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B) :
    Function.Injective B :=
  (injective_iff_map_eq_zero B).mpr fun v hv ↦
    hB.1 v fun w ↦ congrFun (congrArg DFunLike.coe hv) w

/-- Right injectivity of a dual pairing. -/
theorem IsDualPair.injective_right {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B) :
    Function.Injective B.flip :=
  hB.symm.injective_left

/-- If `IsDualPair B`, then `WeakBilin B` is Hausdorff (`T2Space`). -/
theorem IsDualPair.t2Space_left {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B) :
    T2Space (WeakBilin B) :=
  (WeakBilin.isEmbedding hB.injective_left).t2Space

/-- If `IsDualPair B`, then `WeakBilin B.flip` is Hausdorff (`T2Space`). -/
theorem IsDualPair.t2Space_right {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B) :
    T2Space (WeakBilin B.flip) :=
  hB.symm.t2Space_left

/-- Standard example (Section 2.1): any real vector space `U` and its algebraic dual
`Module.Dual ℝ U` form a dual pair under the evaluation pairing. -/
theorem isDualPair_eval (U : Type*) [AddCommGroup U] [Module ℝ U] :
    IsDualPair (Module.Dual.eval ℝ U) := by
  refine ⟨fun v hv ↦ ?_, fun f hf ↦ LinearMap.ext fun v ↦ hf v⟩
  by_contra hv0
  let b := Module.Basis.ofVectorSpace ℝ U
  have hcoord : ∃ i, b.repr v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv0 (b.repr.injective (Finsupp.ext fun i ↦ by simpa using hall i))
  obtain ⟨i, hi⟩ := hcoord
  exact hi (hv (b.coord i))

/-- If `(V, W, B)` is a dual pair and `V` is finite-dimensional, then `W` is finite-dimensional
via the injective map `B.flip : W →ₗ[ℝ] Module.Dual ℝ V` (Section 2.1, lines 210–216). -/
theorem finiteDimensional_right_of_isDualPair {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B)
    [FiniteDimensional ℝ V] : FiniteDimensional ℝ W :=
  FiniteDimensional.of_injective B.flip hB.injective_right

/-- If `(V, W, B)` is a dual pair and `W` is finite-dimensional, then `V` is finite-dimensional. -/
theorem finiteDimensional_left_of_isDualPair {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B)
    [FiniteDimensional ℝ W] : FiniteDimensional ℝ V :=
  finiteDimensional_right_of_isDualPair hB.symm

/-- In finite dimensions, any dual pair `(V, W, B)` forces `W` to be finite-dimensional of the
same dimension `Module.finrank ℝ V = Module.finrank ℝ W` (Section 2.1, lines 210–216). -/
theorem finrank_eq_of_isDualPair {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B)
    [FiniteDimensional ℝ V] :
    Module.finrank ℝ V = Module.finrank ℝ W := by
  have : FiniteDimensional ℝ W := finiteDimensional_right_of_isDualPair hB
  have h1 : Module.finrank ℝ V ≤ Module.finrank ℝ (Module.Dual ℝ W) :=
    LinearMap.finrank_le_finrank_of_injective hB.injective_left
  have h2 : Module.finrank ℝ W ≤ Module.finrank ℝ (Module.Dual ℝ V) :=
    LinearMap.finrank_le_finrank_of_injective hB.injective_right
  rw [Subspace.dual_finrank_eq] at h1 h2
  exact le_antisymm h1 h2

/-- In finite dimensions, any dual pair `(V, W, B)` identifies `W` linearly with `Module.Dual ℝ V`
such that `B v w` becomes the canonical evaluation pairing (Section 2.1, lines 216–220). -/
def dualEquiv_of_isDualPair {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B)
    [FiniteDimensional ℝ V] : W ≃ₗ[ℝ] Module.Dual ℝ V :=
  have : FiniteDimensional ℝ W := finiteDimensional_right_of_isDualPair hB
  (LinearEquiv.ofInjective B.flip hB.injective_right).trans
    (LinearEquiv.ofTop (LinearMap.range B.flip) (Submodule.eq_top_of_finrank_eq (by
      rw [LinearMap.finrank_range_of_inj hB.injective_right, Subspace.dual_finrank_eq,
        finrank_eq_of_isDualPair hB])))

@[simp, grind =] theorem dualEquiv_of_isDualPair_apply {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hB : IsDualPair B) [FiniteDimensional ℝ V] (w : W) (v : V) :
    dualEquiv_of_isDualPair hB w v = B v w := rfl

/-- Representation of weakly continuous linear functionals (Section 2.1, lines 251–258): for a dual
pair `(V, W, B)`, every linear functional `φ : V →ₗ[ℝ] ℝ` continuous on `WeakBilin B` is uniquely
represented as `v ↦ B v w` for `w ∈ W`. -/
theorem existsUnique_of_continuous_weakBilin {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B)
    (φ : V →ₗ[ℝ] ℝ) (hφ : Continuous (φ ∘ (toWeakBilin B).symm)) :
    ∃! w : W, ∀ v : V, φ v = B v w := by
  let f : StrongDual ℝ (WeakBilin B) := ⟨φ.comp (toWeakBilin B).symm.toLinearMap, hφ⟩
  refine ⟨(LinearMap.rightDualEquiv B hB.2).symm f, fun v ↦ ?_, fun w hw ↦ ?_⟩
  · have h := congrArg (fun g : StrongDual ℝ (WeakBilin B) ↦ g (toWeakBilin B v))
      ((LinearMap.rightDualEquiv B hB.2).apply_symm_apply f)
    exact h.symm
  · refine sub_eq_zero.mp (hB.2 (w - (LinearMap.rightDualEquiv B hB.2).symm f) fun v ↦ ?_)
    have h := congrArg (fun g : StrongDual ℝ (WeakBilin B) ↦ g (toWeakBilin B v))
      ((LinearMap.rightDualEquiv B hB.2).apply_symm_apply f)
    change B v (w - (LinearMap.rightDualEquiv B hB.2).symm f) = 0
    rw [map_sub, ← hw v]
    exact sub_eq_zero.mpr h.symm

end DualPairs

section ContinuousFunctionExample

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Integral bilinear pairing `⟨f, g⟩ = ∫ x, f x * g x ∂μ` on `C(X, ℝ)`. -/
def integralPairing [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    C(X, ℝ) →ₗ[ℝ] C(X, ℝ) →ₗ[ℝ] ℝ where
  toFun f :=
    { toFun := fun g ↦ ∫ x, f x * g x ∂μ
      map_add' := fun g₁ g₂ ↦ by
        simp_rw [ContinuousMap.add_apply, mul_add]
        exact integral_add
          (integrableOn_univ.mp
            ((f.continuous.mul g₁.continuous).locallyIntegrable.integrableOn_isCompact
              isCompact_univ))
          (integrableOn_univ.mp
            ((f.continuous.mul g₂.continuous).locallyIntegrable.integrableOn_isCompact
              isCompact_univ))
      map_smul' := fun c g ↦ by
        simp_rw [ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm, RingHom.id_apply]
        exact integral_const_mul c _ }
  map_add' f₁ f₂ := by
    ext g
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, ContinuousMap.add_apply,
      add_mul]
    exact integral_add
      (integrableOn_univ.mp
        ((f₁.continuous.mul g.continuous).locallyIntegrable.integrableOn_isCompact
          isCompact_univ))
      (integrableOn_univ.mp
        ((f₂.continuous.mul g.continuous).locallyIntegrable.integrableOn_isCompact
          isCompact_univ))
  map_smul' c f := by
    ext g
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, ContinuousMap.smul_apply,
      smul_eq_mul, mul_assoc, RingHom.id_apply]
    exact integral_const_mul c _

@[simp, grind =] theorem integralPairing_apply [CompactSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (f g : C(X, ℝ)) :
    integralPairing μ f g = ∫ x, f x * g x ∂μ := rfl

/-- Infinite-dimensional self-duality example (Section 2.1): for a compact space `X` and a finite
Borel measure `μ` of full support (`IsOpenPosMeasure μ`), `C(X, ℝ)` is in self-duality under
`integralPairing μ`. -/
theorem isDualPair_integral [CompactSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    IsDualPair (integralPairing μ) := by
  have hsep : (integralPairing μ).SeparatingLeft := by
    intro f hf
    by_contra hf0
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, f x₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hf0 (ContinuousMap.ext hall)
    have hcont : Continuous fun x ↦ f x ^ 2 := f.continuous.pow 2
    have hpos : 0 < f x₀ ^ 2 := sq_pos_of_ne_zero hx₀
    have hnonneg : 0 ≤ fun x ↦ f x ^ 2 := fun x ↦ sq_nonneg (f x)
    have hint_pos : 0 < ∫ x, f x ^ 2 ∂μ :=
      (integral_pos_iff_support_of_nonneg hnonneg
        (integrableOn_univ.mp (hcont.locallyIntegrable.integrableOn_isCompact
          isCompact_univ))).mpr
        ((isOpen_ne_fun hcont (continuous_const (y := (0 : ℝ)))).measure_pos μ
          ⟨x₀, by simp [hx₀]⟩)
    have hzero := hf f
    simp only [integralPairing_apply, ← sq] at hzero
    linarith
  exact ⟨hsep, fun g hg ↦ hsep g fun f ↦ by
    have hcomm : integralPairing μ g f = integralPairing μ f g := by
      simp only [integralPairing_apply, mul_comm]
    rw [hcomm]; exact hg f⟩

end ContinuousFunctionExample

section WeakDualMap

variable {V₁ W₁ V₂ W₂ : Type*}
  [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
  [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]

/-- The dual (adjoint) linear map `ψ^* : W₂ →ₗ[ℝ] W₁` of a `WeakBilin`-continuous linear map
`ψ : V₁ →ₗ[ℝ] V₂` between dual pairs `(V₁, W₁, B₁)` and `(V₂, W₂, B₂)`. -/
def weakDualMap (B₁ : V₁ →ₗ[ℝ] W₁ →ₗ[ℝ] ℝ) (B₂ : V₂ →ₗ[ℝ] W₂ →ₗ[ℝ] ℝ)
    (hB₁ : IsDualPair B₁) (ψ : V₁ →ₗ[ℝ] V₂)
    (hψ : Continuous (toWeakBilin B₂ ∘ ψ ∘ (toWeakBilin B₁).symm)) : W₂ →ₗ[ℝ] W₁ where
  toFun w₂ :=
    (LinearMap.rightDualEquiv B₁ hB₁.2).symm
      ⟨(B₂.flip w₂).comp ψ, (WeakBilin.eval_continuous B₂ w₂).comp hψ⟩
  map_add' u v := by
    apply (LinearMap.rightDualEquiv B₁ hB₁.2).injective
    simp only [LinearEquiv.apply_symm_apply, map_add]
    ext x
    rfl
  map_smul' c u := by
    apply (LinearMap.rightDualEquiv B₁ hB₁.2).injective
    simp only [LinearEquiv.apply_symm_apply, map_smul, RingHom.id_apply]
    ext x
    rfl

/-- Adjoint identity `B₁ v₁ (weakDualMap ... w₂) = B₂ (ψ v₁) w₂` defining the dual map `ψ^*`. -/
@[simp, grind =] theorem weakDualMap_spec (B₁ : V₁ →ₗ[ℝ] W₁ →ₗ[ℝ] ℝ) (B₂ : V₂ →ₗ[ℝ] W₂ →ₗ[ℝ] ℝ)
    (hB₁ : IsDualPair B₁) (ψ : V₁ →ₗ[ℝ] V₂)
    (hψ : Continuous (toWeakBilin B₂ ∘ ψ ∘ (toWeakBilin B₁).symm)) (v₁ : V₁) (w₂ : W₂) :
    B₁ v₁ (weakDualMap B₁ B₂ hB₁ ψ hψ w₂) = B₂ (ψ v₁) w₂ := by
  have h := congrArg (fun f : StrongDual ℝ (WeakBilin B₁) ↦ f (toWeakBilin B₁ v₁))
    ((LinearMap.rightDualEquiv B₁ hB₁.2).apply_symm_apply
      ⟨(B₂.flip w₂).comp ψ, (WeakBilin.eval_continuous B₂ w₂).comp hψ⟩)
  exact h

/-- Uniqueness of the dual map `ψ^*` when `B₁` separates points of `W₁`. -/
theorem weakDualMap_unique {B₁ : V₁ →ₗ[ℝ] W₁ →ₗ[ℝ] ℝ} {B₂ : V₂ →ₗ[ℝ] W₂ →ₗ[ℝ] ℝ}
    (hB₁ : IsDualPair B₁) {ψ : V₁ →ₗ[ℝ] V₂} {φ : W₂ →ₗ[ℝ] W₁}
    (hφ : ∀ v₁ w₂, B₁ v₁ (φ w₂) = B₂ (ψ v₁) w₂)
    (hψ : Continuous (toWeakBilin B₂ ∘ ψ ∘ (toWeakBilin B₁).symm)) :
    φ = weakDualMap B₁ B₂ hB₁ ψ hψ := by
  ext w₂
  exact sub_eq_zero.mp (hB₁.2 (φ w₂ - weakDualMap B₁ B₂ hB₁ ψ hψ w₂) fun v₁ ↦ by
    rw [map_sub, sub_eq_zero]
    exact (hφ v₁ w₂).trans (weakDualMap_spec B₁ B₂ hB₁ ψ hψ v₁ w₂).symm)

/-- The dual map `ψ^*` is itself continuous for the weak topologies `WeakBilin B₂.flip` and
`WeakBilin B₁.flip`. -/
theorem continuous_weakDualMap (B₁ : V₁ →ₗ[ℝ] W₁ →ₗ[ℝ] ℝ) (B₂ : V₂ →ₗ[ℝ] W₂ →ₗ[ℝ] ℝ)
    (hB₁ : IsDualPair B₁) (ψ : V₁ →ₗ[ℝ] V₂)
    (hψ : Continuous (toWeakBilin B₂ ∘ ψ ∘ (toWeakBilin B₁).symm)) :
    Continuous (toWeakBilin B₁.flip ∘ weakDualMap B₁ B₂ hB₁ ψ hψ ∘ (toWeakBilin B₂.flip).symm) := by
  refine WeakBilin.continuous_of_continuous_eval B₁.flip fun v₁ ↦ ?_
  have heq : (fun w₂ : WeakBilin B₂.flip ↦
      B₁.flip ((toWeakBilin B₁.flip ∘ weakDualMap B₁ B₂ hB₁ ψ hψ ∘
        (toWeakBilin B₂.flip).symm) w₂) v₁) =
      fun w₂ : WeakBilin B₂.flip ↦ B₂.flip w₂ (ψ v₁) := by
    ext w₂
    exact weakDualMap_spec B₁ B₂ hB₁ ψ hψ v₁ ((toWeakBilin B₂.flip).symm w₂)
  rw [heq]
  exact WeakBilin.eval_continuous B₂.flip (ψ v₁)

end WeakDualMap

section ConicDuality

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- **Bipolar theorem for convex cones** (Section 2.1, `(C^\vee)^\vee = \overline{C}`): for a
dual pair `(V, W, B)` and a pointed convex cone `C : PointedCone ℝ V`, the double dual cone
`PointedCone.dual B.flip (PointedCone.dual B (C : Set V))` coincides with the closure of `C` in
`WeakBilin B`. -/
theorem dual_dual_flip_eq_closure {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B)
    (C : PointedCone ℝ V) :
    (PointedCone.dual B.flip (PointedCone.dual B (C : Set V)) : Set V) =
      (toWeakBilin B) ⁻¹' closure (X := WeakBilin B) ((toWeakBilin B) '' (C : Set V)) := by
  have : T2Space (WeakBilin B) := hB.t2Space_left
  let Cw : PointedCone ℝ (WeakBilin B) := C.map (toWeakBilin B).toLinearMap
  let Cbar : ProperCone ℝ (WeakBilin B) :=
    { toSubmodule := Cw.closure
      isClosed' := isClosed_closure }
  refine Subset.antisymm (fun v hv ↦ ?_) ?_
  · by_contra hv_not
    have hv_not' : toWeakBilin B v ∉ Cbar := hv_not
    obtain ⟨f, hf_nonneg, hfv_lt⟩ := Cbar.hyperplane_separation_point hv_not'
    let w : W := (LinearMap.rightDualEquiv B hB.2).symm f
    have hfw : ∀ x : V, f (toWeakBilin B x) = B x w := fun x ↦ by
      have h := congrArg (fun g : StrongDual ℝ (WeakBilin B) ↦ g (toWeakBilin B x))
        ((LinearMap.rightDualEquiv B hB.2).apply_symm_apply f)
      exact h.symm
    have hw_dual : w ∈ PointedCone.dual B (C : Set V) := fun x hx ↦ by
      rw [← hfw x]
      exact hf_nonneg (toWeakBilin B x) (subset_closure ⟨x, hx, rfl⟩)
    have hvw_nonneg : 0 ≤ B v w := hv hw_dual
    rw [← hfw v] at hvw_nonneg
    linarith
  · intro v hv w hw
    have hcl : IsClosed (X := WeakBilin B) {x : WeakBilin B | 0 ≤ B ((toWeakBilin B).symm x) w} :=
      isClosed_Ici.preimage (WeakBilin.eval_continuous B w)
    exact closure_minimal (by rintro _ ⟨x, hx, rfl⟩; exact hw hx) hcl hv

/-- Two pointed convex cones `C : PointedCone ℝ V` and `D : PointedCone ℝ W` are in
*conic duality* (`IsConicPairing B C D`) when `D = C^\vee` and `C = D^\vee`. -/
def IsConicPairing (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (C : PointedCone ℝ V) (D : PointedCone ℝ W) : Prop :=
  D = PointedCone.dual B (C : Set V) ∧ C = PointedCone.dual B.flip (D : Set W)

/-- Definitional unfolding of `IsConicPairing`. -/
theorem isConicPairing_def (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (C : PointedCone ℝ V) (D : PointedCone ℝ W) :
    IsConicPairing B C D =
      (D = PointedCone.dual B (C : Set V) ∧ C = PointedCone.dual B.flip (D : Set W)) := rfl

@[simp, grind =] theorem isConicPairing_iff {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} {C : PointedCone ℝ V}
    {D : PointedCone ℝ W} :
    IsConicPairing B C D ↔
      D = PointedCone.dual B (C : Set V) ∧ C = PointedCone.dual B.flip (D : Set W) := Iff.rfl

/-- Symmetry of conic pairings. -/
theorem IsConicPairing.symm {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} {C : PointedCone ℝ V} {D : PointedCone ℝ W}
    (h : IsConicPairing B C D) : IsConicPairing B.flip D C :=
  ⟨h.2, h.1⟩

/-- If `(C, D)` is a conic pairing, then `toWeakBilin B '' C` is closed in `WeakBilin B`. -/
theorem IsConicPairing.isClosed_left {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} {C : PointedCone ℝ V}
    {D : PointedCone ℝ W} (h : IsConicPairing B C D) :
    IsClosed (X := WeakBilin B) ((toWeakBilin B) '' (C : Set V)) := by
  let Bw : W →ₗ[ℝ] WeakBilin B →ₗ[ℝ] ℝ := (B.comp (toWeakBilin B).symm.toLinearMap).flip
  have himg : (toWeakBilin B) '' (C : Set V) =
      (PointedCone.dual Bw (D : Set W) : Set (WeakBilin B)) := by
    ext x
    simp only [mem_image, SetLike.mem_coe, PointedCone.mem_dual, Bw, LinearMap.flip_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
    refine ⟨?_, fun hx ↦ ⟨(toWeakBilin B).symm x, ?_, rfl⟩⟩
    · rintro ⟨y, hy, rfl⟩ w hw
      rw [h.2] at hy
      exact hy hw
    · rw [h.2]
      exact hx
  rw [himg]
  exact PointedCone.isClosed_dual (p := Bw) fun w ↦ WeakBilin.eval_continuous B w

/-- Characterization of conic pairings in a dual pair: `IsConicPairing B C D` holds iff
`D = C^\vee` and `toWeakBilin B '' C` is weakly closed. -/
theorem isConicPairing_iff_isClosed {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B)
    (C : PointedCone ℝ V) (D : PointedCone ℝ W) :
    IsConicPairing B C D ↔
      D = PointedCone.dual B (C : Set V) ∧
        IsClosed (X := WeakBilin B) ((toWeakBilin B) '' (C : Set V)) := by
  refine ⟨fun h ↦ ⟨h.1, h.isClosed_left⟩, fun ⟨hD, hC⟩ ↦ ⟨hD, ?_⟩⟩
  ext v
  change v ∈ C ↔ v ∈ (PointedCone.dual B.flip (D : Set W) : Set V)
  rw [hD, dual_dual_flip_eq_closure hB C, mem_preimage, hC.closure_eq]
  exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, by rintro ⟨x, hx, hxv⟩; exact (toWeakBilin B).injective hxv ▸ hx⟩

/-- Positivity compatibility with dual maps (Section 2.1): for conic pairings `(C₁, D₁)` and
`(C₂, D₂)` and a weakly continuous linear map `ψ`, `ψ(C₁) ⊆ C₂` iff `ψ^*(D₂) ⊆ D₁`. -/
theorem map_cone_le_iff_weakDualMap_le {V₁ W₁ V₂ W₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    {B₁ : V₁ →ₗ[ℝ] W₁ →ₗ[ℝ] ℝ} {B₂ : V₂ →ₗ[ℝ] W₂ →ₗ[ℝ] ℝ}
    (hB₁ : IsDualPair B₁)
    {C₁ : PointedCone ℝ V₁} {D₁ : PointedCone ℝ W₁} (hCD₁ : IsConicPairing B₁ C₁ D₁)
    {C₂ : PointedCone ℝ V₂} {D₂ : PointedCone ℝ W₂} (hCD₂ : IsConicPairing B₂ C₂ D₂)
    (ψ : V₁ →ₗ[ℝ] V₂) (hψ : Continuous (toWeakBilin B₂ ∘ ψ ∘ (toWeakBilin B₁).symm)) :
    C₁.map ψ ≤ C₂ ↔ D₂.map (weakDualMap B₁ B₂ hB₁ ψ hψ) ≤ D₁ := by
  constructor
  · intro hmap
    rintro _ ⟨w₂, hw₂, rfl⟩
    rw [hCD₁.1]
    intro v₁ hv₁
    change 0 ≤ B₁ v₁ (weakDualMap B₁ B₂ hB₁ ψ hψ w₂)
    rw [weakDualMap_spec]
    have hψv : ψ v₁ ∈ C₂ := hmap ⟨v₁, hv₁, rfl⟩
    rw [hCD₂.1] at hw₂
    exact hw₂ hψv
  · intro hdual
    rintro _ ⟨v₁, hv₁, rfl⟩
    rw [hCD₂.2]
    intro w₂ hw₂
    change 0 ≤ B₂ (ψ v₁) w₂
    rw [← weakDualMap_spec B₁ B₂ hB₁ ψ hψ]
    have hdw : weakDualMap B₁ B₂ hB₁ ψ hψ w₂ ∈ D₁ := hdual ⟨w₂, hw₂, rfl⟩
    rw [hCD₁.1] at hdw
    exact hdw hv₁

end ConicDuality

section SubspacesAndQuotients

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The annihilator submodule `S^\perp = {w ∈ W | ∀ v ∈ S, B v w = 0}` in `W`. -/
def annihilatorSubmodule (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (S : Set V) : Submodule ℝ W where
  carrier := {w : W | ∀ v ∈ S, B v w = 0}
  zero_mem' _ _ := map_zero _
  add_mem' ha hb v hv := by rw [map_add, ha v hv, hb v hv, add_zero]
  smul_mem' c _ ha v hv := by rw [map_smul, ha v hv, smul_eq_mul, mul_zero]

@[simp, grind =] theorem mem_annihilatorSubmodule_iff {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} {S : Set V}
    {w : W} : w ∈ annihilatorSubmodule B S ↔ ∀ v ∈ S, B v w = 0 := Iff.rfl

/-- `annihilatorSubmodule B S` is closed in `WeakBilin B.flip`. -/
theorem isClosed_annihilatorSubmodule (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (S : Set V) :
    IsClosed (X := WeakBilin B.flip)
      ((toWeakBilin B.flip) '' (annihilatorSubmodule B S : Set W)) := by
  have heq : ((toWeakBilin B.flip) '' (annihilatorSubmodule B S : Set W)) =
      ⋂ v ∈ S, {w : WeakBilin B.flip | B.flip w v = 0} := by
    ext w
    simp only [mem_image, SetLike.mem_coe, mem_annihilatorSubmodule_iff, mem_iInter,
      mem_ofPred_eq]
    exact ⟨by rintro ⟨x, hx, rfl⟩ v hv; exact hx v hv,
      fun h ↦ ⟨(toWeakBilin B.flip).symm w, h, rfl⟩⟩
  rw [heq]
  exact isClosed_biInter fun v _ ↦ isClosed_eq (WeakBilin.eval_continuous B.flip v) continuous_const

/-- Bipolar of a submodule in a dual pair: if `K : Submodule ℝ V` has weakly closed image in
`WeakBilin B`, then `(K^\perp)^\perp = K`. -/
theorem annihilator_annihilator_eq_of_isClosed {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B)
    (K : Submodule ℝ V) (hK : IsClosed (X := WeakBilin B) ((toWeakBilin B) '' (K : Set V))) :
    annihilatorSubmodule B.flip (annihilatorSubmodule B (K : Set V) : Set W) = K := by
  have : T2Space (WeakBilin B) := hB.t2Space_left
  let Kw : Submodule ℝ (WeakBilin B) := K.map (toWeakBilin B).toLinearMap
  have hKw : IsClosed (X := WeakBilin B) (Kw : Set (WeakBilin B)) := by
    simpa [Kw] using hK
  ext v
  refine ⟨fun hv ↦ ?_, fun hv w hw ↦ hw v hv⟩
  by_contra hvK
  have hvKw : toWeakBilin B v ∉ Kw := fun h ↦ by
    rcases h with ⟨x, hx, hxv⟩
    exact hvK ((toWeakBilin B).injective hxv ▸ hx)
  obtain ⟨f, u, hfu, hvu⟩ :=
    geometric_hahn_banach_closed_point (E := WeakBilin B) Kw.convex hKw hvKw
  have hf0 : ∀ x ∈ K, f (toWeakBilin B x) = 0 := fun x hx ↦ by
    have h0 : f (toWeakBilin B 0) < u := hfu (toWeakBilin B 0) ⟨0, K.zero_mem, rfl⟩
    rw [map_zero] at h0
    by_contra hfx
    have hscale := hfu (toWeakBilin B (((u + 1) / f (toWeakBilin B x)) • x))
      ⟨((u + 1) / f (toWeakBilin B x)) • x, K.smul_mem _ hx, rfl⟩
    have hsmul : f (toWeakBilin B (((u + 1) / f (toWeakBilin B x)) • x)) =
        ((u + 1) / f (toWeakBilin B x)) * f (toWeakBilin B x) := by
      change f (((u + 1) / f (toWeakBilin B x)) • toWeakBilin B x) = _
      rw [map_smul, smul_eq_mul]
    rw [hsmul, div_mul_cancel₀ _ hfx] at hscale
    linarith
  let w : W := (LinearMap.rightDualEquiv B hB.2).symm f
  have hfw : ∀ x : V, f (toWeakBilin B x) = B x w := fun x ↦ by
    have h := congrArg (fun g : StrongDual ℝ (WeakBilin B) ↦ g (toWeakBilin B x))
      ((LinearMap.rightDualEquiv B hB.2).apply_symm_apply f)
    exact h.symm
  have hw_ann : w ∈ annihilatorSubmodule B (K : Set V) := fun x hx ↦ by
    rw [← hfw x]; exact hf0 x hx
  have hvw0 : B v w = 0 := hv w hw_ann
  rw [← hfw v] at hvw0
  have h0u : (0 : ℝ) < u := by simpa using hfu (toWeakBilin B 0) ⟨0, K.zero_mem, rfl⟩
  linarith

/-- Induced bilinear pairing between a subspace `U` (via injective `ι : U →ₗ[ℝ] V`) and the
quotient `W ⧸ (range ι)^\perp`. -/
def inducedSubspacePairing {U : Type*} [AddCommGroup U] [Module ℝ U]
    (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (ι : U →ₗ[ℝ] V) :
    U →ₗ[ℝ] (W ⧸ annihilatorSubmodule B (Set.range ι)) →ₗ[ℝ] ℝ :=
  (Submodule.liftQ (annihilatorSubmodule B (Set.range ι)) (B.comp ι).flip
    (fun _w hw ↦ LinearMap.ext fun u ↦ hw (ι u) (Set.mem_range_self u))).flip

@[simp, grind =] theorem inducedSubspacePairing_apply_mk {U : Type*} [AddCommGroup U] [Module ℝ U]
    (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (ι : U →ₗ[ℝ] V) (u : U) (w : W) :
    inducedSubspacePairing B ι u (Submodule.Quotient.mk w) = B (ι u) w := rfl

/-- When `B` is a dual pair and `ι : U →ₗ[ℝ] V` is injective, `inducedSubspacePairing B ι` is a
dual pair between `U` and `W ⧸ (range ι)^\perp`. -/
theorem isDualPair_inducedSubspacePairing {U : Type*} [AddCommGroup U] [Module ℝ U]
    {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B) {ι : U →ₗ[ℝ] V} (hι : Function.Injective ι) :
    IsDualPair (inducedSubspacePairing B ι) := by
  refine ⟨fun u hu ↦ hι ?_, fun q hq ↦ ?_⟩
  · rw [map_zero]
    refine hB.1 (ι u) fun w ↦ ?_
    exact hu ((annihilatorSubmodule B (Set.range ι)).mkQ w)
  · obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective (annihilatorSubmodule B (Set.range ι)) q
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rintro _ ⟨u, rfl⟩
    exact hq u

/-- **Lemma 3.3**: for a conic pairing `(C, D)` in a dual pair `(V, W, B)` and
an injective linear map `ι : U →ₗ[ℝ] V`, the preimage cone `B_cone := C.comap ι` and the weak
closure `E_cone := (D.map π).closure` in `W ⧸ (range ι)^\perp` form a conic pairing. -/
theorem isConicPairing_comap_closure_map {U : Type*} [AddCommGroup U] [Module ℝ U]
    {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B)
    {C : PointedCone ℝ V} {D : PointedCone ℝ W} (hCD : IsConicPairing B C D)
    {ι : U →ₗ[ℝ] V} (hι : Function.Injective ι) :
    let π := (annihilatorSubmodule B (Set.range ι)).mkQ
    let B' := inducedSubspacePairing B ι
    IsConicPairing B' (C.comap ι)
      ((PointedCone.closure ((D.map π).map (toWeakBilin B'.flip).toLinearMap)).comap
        (toWeakBilin B'.flip).toLinearMap) := by
  intro π B'
  have hB' : IsDualPair B' := isDualPair_inducedSubspacePairing hB hι
  let Ew : PointedCone ℝ (WeakBilin B'.flip) :=
    PointedCone.closure ((D.map π).map (toWeakBilin B'.flip).toLinearMap)
  let E : PointedCone ℝ (W ⧸ annihilatorSubmodule B (Set.range ι)) :=
    Ew.comap (toWeakBilin B'.flip).toLinearMap
  have hE_eq : E = PointedCone.dual B' (C.comap ι : Set U) := by
    refine le_antisymm ?_ ?_
    · let Bw' : U →ₗ[ℝ] WeakBilin B'.flip →ₗ[ℝ] ℝ :=
        (B'.flip.comp (toWeakBilin B'.flip).symm.toLinearMap).flip
      have hsub : ((D.map π).map (toWeakBilin B'.flip).toLinearMap : Set (WeakBilin B'.flip)) ⊆
          (PointedCone.dual Bw' (C.comap ι : Set U) : Set (WeakBilin B'.flip)) := by
        rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ u hu
        change 0 ≤ B (ι u) w
        rw [hCD.1] at hw
        exact hw hu
      have hcl : IsClosed (X := WeakBilin B'.flip)
          (PointedCone.dual Bw' (C.comap ι : Set U) : Set (WeakBilin B'.flip)) :=
        PointedCone.isClosed_dual (p := Bw') fun u ↦ WeakBilin.eval_continuous B'.flip u
      intro q hq
      exact closure_minimal hsub hcl hq
    · intro x hx
      by_contra hxE
      have : T2Space (WeakBilin B'.flip) := hB'.symm.t2Space_left
      let Eproper : ProperCone ℝ (WeakBilin B'.flip) :=
        { toSubmodule := Ew
          isClosed' := isClosed_closure }
      have hxEw : toWeakBilin B'.flip x ∉ Eproper := hxE
      obtain ⟨f, hf_nonneg, hfx_lt⟩ := Eproper.hyperplane_separation_point hxEw
      let u : U := (LinearMap.leftDualEquiv B' hB'.1).symm f
      have hfu : ∀ q : W ⧸ annihilatorSubmodule B (Set.range ι),
          f (toWeakBilin B'.flip q) = B' u q := fun q ↦ by
        have h := congrArg (fun g : StrongDual ℝ (WeakBilin B'.flip) ↦ g (toWeakBilin B'.flip q))
          ((LinearMap.leftDualEquiv B' hB'.1).apply_symm_apply f)
        exact h.symm
      have hu_C : ι u ∈ C := by
        rw [hCD.2]
        intro w hw
        have hmem : toWeakBilin B'.flip (π w) ∈
            (D.map π).map (toWeakBilin B'.flip).toLinearMap := ⟨π w, ⟨w, hw, rfl⟩, rfl⟩
        have hnonneg := hf_nonneg (toWeakBilin B'.flip (π w)) (subset_closure hmem)
        rw [hfu (π w)] at hnonneg
        exact hnonneg
      have hxu : 0 ≤ B' u x := hx hu_C
      rw [← hfu x] at hxu
      linarith
  have hB_eq : C.comap ι = PointedCone.dual B'.flip (E : Set _) := by
    rw [hE_eq]
    ext u
    change u ∈ C.comap ι ↔ u ∈ (PointedCone.dual B'.flip (PointedCone.dual B' (C.comap ι : Set U)) :
      Set U)
    rw [dual_dual_flip_eq_closure hB' (C.comap ι), mem_preimage]
    have hcl_B : IsClosed (X := WeakBilin B') ((toWeakBilin B') '' (C.comap ι : Set U)) := by
      have himg : ((toWeakBilin B') '' (C.comap ι : Set U)) =
          (toWeakBilin B ∘ ι ∘ (toWeakBilin B').symm) ⁻¹' ((toWeakBilin B) '' (C : Set V)) := by
        ext q
        simp only [mem_image, SetLike.mem_coe, PointedCone.mem_comap, mem_preimage, comp_apply]
        exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨ι x, hx, rfl⟩,
          by rintro ⟨y, hy, hyq⟩; exact ⟨(toWeakBilin B').symm q,
            by have h := (toWeakBilin B).injective hyq; simpa [h] using hy, rfl⟩⟩
      have hcont : Continuous (toWeakBilin B ∘ ι ∘ (toWeakBilin B').symm) := by
        refine WeakBilin.continuous_of_continuous_eval B fun w ↦ ?_
        have heq : (fun u : WeakBilin B' ↦
            B ((toWeakBilin B ∘ ι ∘ (toWeakBilin B').symm) u) w) =
            fun u : WeakBilin B' ↦ B' u (π w) := funext fun _ ↦ rfl
        rw [heq]
        exact WeakBilin.eval_continuous B' (π w)
      rw [himg]
      exact hCD.isClosed_left.preimage hcont
    rw [hcl_B.closure_eq]
    exact ⟨fun hu ↦ ⟨u, hu, rfl⟩, by rintro ⟨x, hx, hxu⟩; exact (toWeakBilin B').injective hxu ▸ hx⟩
  exact ⟨hE_eq, hB_eq⟩

/-- **Subspace weak topology** (Section 3.4, line 597): the weak topology `WeakBilin B'` on `U`
induced by `W ⧸ (range ι)^\perp` coincides with the subspace topology inherited from `WeakBilin B`
along `ι : U →ₗ[ℝ] V`. -/
theorem isInducing_toWeakBilin_inducedSubspacePairing {U : Type*} [AddCommGroup U] [Module ℝ U]
    (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (ι : U →ₗ[ℝ] V) :
    let B' := inducedSubspacePairing B ι
    IsInducing (toWeakBilin B ∘ ι ∘ (toWeakBilin B').symm) := by
  intro B'
  let iMap : WeakBilin B' → WeakBilin B := toWeakBilin B ∘ ι ∘ (toWeakBilin B').symm
  rw [isInducing_iff]
  refine le_antisymm ?_ ?_
  · refine continuous_iff_le_induced.mp ?_
    refine WeakBilin.continuous_of_continuous_eval B fun w ↦ ?_
    have heq : (fun u : WeakBilin B' ↦ B (iMap u) w) =
        fun u : WeakBilin B' ↦ B' u ((annihilatorSubmodule B (Set.range ι)).mkQ w) :=
      funext fun _ ↦ rfl
    rw [heq]
    exact WeakBilin.eval_continuous B' _
  · refine continuous_iff_le_induced.mp ?_
    exact @continuous_pi _ _ _
      (TopologicalSpace.induced iMap (WeakBilin.instTopologicalSpace B))
      (fun _ ↦ inferInstance) _ fun q ↦ by
        obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective (annihilatorSubmodule B (Set.range ι)) q
        exact @Continuous.comp _ _ _
          (TopologicalSpace.induced iMap (WeakBilin.instTopologicalSpace B))
          (WeakBilin.instTopologicalSpace B) _ _ _ (WeakBilin.eval_continuous B w)
          continuous_induced_dom

/-- Induced bilinear pairing between `K^\perp = annihilatorSubmodule B.flip (ker π)` and `X` along
a surjective linear map `π : W →ₗ[ℝ] X` (Section 3.4, lines 584–593). -/
def inducedQuotientPairing {X : Type*} [AddCommGroup X] [Module ℝ X]
    (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (π : W →ₗ[ℝ] X) (hπ : Function.Surjective π) :
    annihilatorSubmodule B.flip (LinearMap.ker π : Set W) →ₗ[ℝ] X →ₗ[ℝ] ℝ where
  toFun u :=
    ((LinearMap.ker π).liftQ (B u.1) (fun w hw ↦ u.2 w hw)).comp
      (π.quotKerEquivOfSurjective hπ).symm.toLinearMap
  map_add' u₁ u₂ := LinearMap.ext fun x ↦ by
    obtain ⟨w, rfl⟩ := hπ x
    have hq : (π.quotKerEquivOfSurjective hπ).symm (π w) = Submodule.Quotient.mk w :=
      (π.quotKerEquivOfSurjective hπ).injective (by simp)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hq, LinearMap.add_apply]
    change B (u₁ + u₂).1 w = B u₁.1 w + B u₂.1 w
    rw [Submodule.coe_add, map_add, LinearMap.add_apply]
  map_smul' r u := LinearMap.ext fun x ↦ by
    obtain ⟨w, rfl⟩ := hπ x
    have hq : (π.quotKerEquivOfSurjective hπ).symm (π w) = Submodule.Quotient.mk w :=
      (π.quotKerEquivOfSurjective hπ).injective (by simp)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hq, LinearMap.smul_apply,
      RingHom.id_apply]
    change B (r • u).1 w = r • B u.1 w
    rw [Submodule.coe_smul_of_tower, map_smul, LinearMap.smul_apply]

@[simp, grind =] theorem inducedQuotientPairing_apply_map {X : Type*} [AddCommGroup X] [Module ℝ X]
    (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (π : W →ₗ[ℝ] X) (hπ : Function.Surjective π)
    (u : annihilatorSubmodule B.flip (LinearMap.ker π : Set W)) (w : W) :
    inducedQuotientPairing B π hπ u (π w) = B u.1 w := by
  have hq : (π.quotKerEquivOfSurjective hπ).symm (π w) = Submodule.Quotient.mk w :=
    (π.quotKerEquivOfSurjective hπ).injective (by simp)
  simp only [inducedQuotientPairing, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearEquiv.coe_coe, hq]
  rfl

/-- When `IsDualPair B`, `π : W →ₗ[ℝ] X` is surjective, and `ker π` is weakly closed in
`WeakBilin B.flip`, `inducedQuotientPairing B π hπ` is a dual pair (Section 3.4, lines 594–595). -/
theorem isDualPair_inducedQuotientPairing {X : Type*} [AddCommGroup X] [Module ℝ X]
    {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B)
    {π : W →ₗ[ℝ] X} (hπ : Function.Surjective π)
    (hK : IsClosed (X := WeakBilin B.flip) ((toWeakBilin B.flip) '' (LinearMap.ker π : Set W))) :
    IsDualPair (inducedQuotientPairing B π hπ) := by
  refine ⟨fun u hu ↦ Subtype.ext (hB.1 u.1 fun w ↦ by simpa using hu (π w)), fun x hx ↦ ?_⟩
  obtain ⟨w, rfl⟩ := hπ x
  have hw_ann : w ∈ annihilatorSubmodule B.flip.flip
      (annihilatorSubmodule B.flip (LinearMap.ker π : Set W) : Set V) := fun v hv ↦ by
    simpa using hx ⟨v, hv⟩
  rw [annihilator_annihilator_eq_of_isClosed hB.symm (LinearMap.ker π) hK] at hw_ann
  exact LinearMap.mem_ker.mp hw_ann

/-- **Quotient weak topology** (Section 3.4, line 597): for any surjective linear map
`π : W →ₗ[ℝ] X`, the weak topology `WeakBilin (inducedQuotientPairing B π hπ).flip` on `X` induced
by `U = (ker π)^\perp` coincides with the quotient topology of `WeakBilin B.flip` along `π`. -/
theorem isQuotientMap_toWeakBilin_inducedQuotientPairing {X : Type*} [AddCommGroup X] [Module ℝ X]
    (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (π : W →ₗ[ℝ] X) (hπ : Function.Surjective π) :
    let B_X := inducedQuotientPairing B π hπ
    IsQuotientMap (toWeakBilin B_X.flip ∘ π ∘ (toWeakBilin B.flip).symm) := by
  classical
  intro B_X
  let q : WeakBilin B.flip → WeakBilin B_X.flip :=
    toWeakBilin B_X.flip ∘ π ∘ (toWeakBilin B.flip).symm
  have hq_cont : Continuous q := by
    refine WeakBilin.continuous_of_continuous_eval B_X.flip fun u ↦ ?_
    have heq : (fun w : WeakBilin B.flip ↦ B_X.flip (q w) u) =
        fun w : WeakBilin B.flip ↦ B.flip w u.1 := funext fun w ↦
      inducedQuotientPairing_apply_map B π hπ u ((toWeakBilin B.flip).symm w)
    rw [heq]
    exact WeakBilin.eval_continuous B.flip u.1
  rw [isQuotientMap_iff, isCoinducing_iff]
  refine ⟨fun O ↦ ⟨fun hO_pre ↦ ?_, fun hO ↦ hO.preimage hq_cont⟩, fun x ↦ ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro x₀ hx₀
    obtain ⟨w₀, hw₀⟩ := hπ ((toWeakBilin B_X.flip).symm x₀)
    have hqw₀ : q (toWeakBilin B.flip w₀) = x₀ :=
      (toWeakBilin B_X.flip).symm.injective hw₀
    have hmem_pre : toWeakBilin B.flip w₀ ∈ q ⁻¹' O := by
      change q (toWeakBilin B.flip w₀) ∈ O; rwa [hqw₀]
    obtain ⟨F, r, hr, hball⟩ := (B.flip.weakBilin_withSeminorms.mem_nhds_iff
      (toWeakBilin B.flip w₀) (q ⁻¹' O)).mp (hO_pre.mem_nhds hmem_pre)
    let U := annihilatorSubmodule B.flip (LinearMap.ker π : Set W)
    let S : Submodule ℝ V := Submodule.span ℝ (F : Set V)
    have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ F.finite_toSet
    let S₀ : Submodule ℝ S := U.comap S.subtype
    obtain ⟨S₁, hcompl⟩ := S₀.exists_isCompl
    let res : LinearMap.ker π →ₗ[ℝ] Module.Dual ℝ S₁ :=
      { toFun := fun k ↦
          { toFun := fun s₁ ↦ B s₁.1.1 k.1
            map_add' := fun a b ↦ by
              change B (a.1.1 + b.1.1) k.1 = _; rw [map_add, LinearMap.add_apply]
            map_smul' := fun c a ↦ by
              change B (c • a.1.1) k.1 = _; rw [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
        map_add' := fun k₁ k₂ ↦ LinearMap.ext fun s₁ ↦ map_add (B s₁.1.1) k₁.1 k₂.1
        map_smul' := fun c k ↦ LinearMap.ext fun s₁ ↦ map_smul (B s₁.1.1) c k.1 }
    have hres_surj : Function.Surjective res := by
      rw [← LinearMap.range_eq_top]
      by_contra hne_top
      have hnt : Nontrivial (Module.Dual ℝ S₁ ⧸ LinearMap.range res) :=
        Submodule.Quotient.nontrivial_iff.mpr hne_top
      obtain ⟨q₀, hq₀⟩ := exists_ne (0 : Module.Dual ℝ S₁ ⧸ LinearMap.range res)
      have hnot_zero : ¬ ∀ φ : Module.Dual ℝ (Module.Dual ℝ S₁ ⧸ LinearMap.range res),
          φ q₀ = 0 := fun hall ↦ hq₀ ((isDualPair_eval _).1 q₀ hall)
      push Not at hnot_zero
      obtain ⟨φ, hφ_ne⟩ := hnot_zero
      let evS₁ : S₁ ≃ₗ[ℝ] Module.Dual ℝ (Module.Dual ℝ S₁) :=
        dualEquiv_of_isDualPair (isDualPair_eval S₁).symm
      let s₁ : S₁ := evS₁.symm (φ.comp (LinearMap.range res).mkQ)
      have hs₁_U : s₁.1 ∈ S₀ := by
        intro k hk
        have h := congrArg (fun g : Module.Dual ℝ (Module.Dual ℝ S₁) ↦ g (res ⟨k, hk⟩))
          (evS₁.apply_symm_apply (φ.comp (LinearMap.range res).mkQ))
        have hev : evS₁ s₁ (res ⟨k, hk⟩) = res ⟨k, hk⟩ s₁ :=
          dualEquiv_of_isDualPair_apply (isDualPair_eval S₁).symm s₁ (res ⟨k, hk⟩)
        have hmk0 : (LinearMap.range res).mkQ (res ⟨k, hk⟩) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self res ⟨k, hk⟩)
        change evS₁ s₁ (res ⟨k, hk⟩) = _ at h
        rw [hev, LinearMap.comp_apply, hmk0, map_zero] at h
        exact h
      have hmem_inf : s₁.1 ∈ S₀ ⊓ S₁ := ⟨hs₁_U, s₁.2⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem_inf
      have hs₁0 : s₁ = 0 := Subtype.ext hmem_inf
      obtain ⟨f₀, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range res) q₀
      apply hφ_ne
      have h := congrArg (fun g : Module.Dual ℝ (Module.Dual ℝ S₁) ↦ g f₀)
        (evS₁.apply_symm_apply (φ.comp (LinearMap.range res).mkQ))
      change evS₁ s₁ f₀ = _ at h
      rw [hs₁0, map_zero] at h
      exact h.symm
    have hdecomp : ∀ v : F, ∃ (u : U) (s₁ : S₁), (v : V) = u.1 + s₁.1.1 := fun v ↦ by
      have hvS : (v : V) ∈ S := Submodule.subset_span v.2
      have htop : (⟨(v : V), hvS⟩ : S) ∈ S₀ ⊔ S₁ := by
        rw [hcompl.sup_eq_top]; trivial
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp htop
      exact ⟨⟨y.1, hy⟩, ⟨z, hz⟩, congrArg Subtype.val hyz.symm⟩
    choose uF s₁F hdecomp_eq using hdecomp
    let F_U : Finset U := F.attach.image uF
    have hnhds_X : (F_U.sup B_X.flip.toSeminormFamily).ball x₀ r ∈ 𝓝 x₀ :=
      (B_X.flip.weakBilin_withSeminorms.mem_nhds_iff x₀ _).mpr ⟨F_U, r, hr, Subset.rfl⟩
    refine Filter.mem_of_superset hnhds_X fun x hx ↦ ?_
    obtain ⟨w, hw⟩ := hπ ((toWeakBilin B_X.flip).symm x)
    have hqx : q (toWeakBilin B.flip w) = x := (toWeakBilin B_X.flip).symm.injective hw
    let target : Module.Dual ℝ S₁ :=
      { toFun := fun s₁ ↦ B s₁.1.1 (w₀ - w)
        map_add' := fun a b ↦ by
          change B (a.1.1 + b.1.1) (w₀ - w) = _; rw [map_add, LinearMap.add_apply]
        map_smul' := fun c a ↦ by
          change B (c • a.1.1) (w₀ - w) = _; rw [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
    obtain ⟨k, hk⟩ := hres_surj target
    have hmem_ball : (w + k.1 : W) ∈ (F.sup B.flip.toSeminormFamily).ball w₀ r := by
      rw [Seminorm.mem_ball, Seminorm.finset_sup_apply, ← NNReal.coe_mk r hr.le]
      refine NNReal.coe_lt_coe.mpr
        ((Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr ?_)).mpr fun v hv ↦ ?_)
      · exact ne_of_gt (Subtype.mk_lt_mk.mpr hr)
      · change |B v (w + k.1 - w₀)| < r
        have hks₁ : B (s₁F ⟨v, hv⟩).1.1 k.1 = B (s₁F ⟨v, hv⟩).1.1 (w₀ - w) :=
          congrFun (congrArg DFunLike.coe hk) (s₁F ⟨v, hv⟩)
        have hku : B (uF ⟨v, hv⟩).1 k.1 = 0 := (uF ⟨v, hv⟩).2 k.1 k.2
        have hv_eq : v = (uF ⟨v, hv⟩).1 + (s₁F ⟨v, hv⟩).1.1 := hdecomp_eq ⟨v, hv⟩
        have hval : B v (w + k.1 - w₀) = B (uF ⟨v, hv⟩).1 (w - w₀) := by
          conv_lhs => rw [hv_eq]
          rw [map_add, LinearMap.add_apply,
            show w + k.1 - w₀ = (w - w₀) + k.1 by abel,
            map_add, map_add, hku, add_zero, hks₁, map_sub, map_sub, map_sub]
          ring
        rw [hval]
        have hx' : (toWeakBilin B_X.flip).symm x ∈
            (F_U.sup B_X.flip.toSeminormFamily).ball ((toWeakBilin B_X.flip).symm x₀) r := hx
        rw [Seminorm.mem_ball] at hx'
        have hx_u : (B_X.flip.toSeminormFamily (uF ⟨v, hv⟩))
            ((toWeakBilin B_X.flip).symm x - (toWeakBilin B_X.flip).symm x₀) < r := by
          have hle : B_X.flip.toSeminormFamily (uF ⟨v, hv⟩) ≤ F_U.sup B_X.flip.toSeminormFamily :=
            Finset.le_sup (Finset.mem_image_of_mem uF (Finset.mem_attach F ⟨v, hv⟩))
          exact lt_of_le_of_lt
            (hle ((toWeakBilin B_X.flip).symm x - (toWeakBilin B_X.flip).symm x₀)) hx'
        have hbx : (B_X.flip.toSeminormFamily (uF ⟨v, hv⟩))
            ((toWeakBilin B_X.flip).symm x - (toWeakBilin B_X.flip).symm x₀) =
            |B (uF ⟨v, hv⟩).1 (w - w₀)| := by
          change |B_X (uF ⟨v, hv⟩) ((toWeakBilin B_X.flip).symm x -
            (toWeakBilin B_X.flip).symm x₀)| = _
          rw [← hw, ← hw₀, ← map_sub, inducedQuotientPairing_apply_map]
        rwa [← hbx]
    have hqwk : q (toWeakBilin B.flip (w + k.1)) = x := by
      change toWeakBilin B_X.flip (π (w + k.1)) = x
      rw [map_add, LinearMap.mem_ker.mp k.2, add_zero]
      exact hqx
    rw [← hqwk]
    exact hball hmem_ball
  · obtain ⟨w, hw⟩ := hπ ((toWeakBilin B_X.flip).symm x)
    exact ⟨toWeakBilin B.flip w, (toWeakBilin B_X.flip).symm.injective hw⟩

end SubspacesAndQuotients

end Papers.arxiv_2608_16395
