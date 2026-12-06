module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. D. Khanh, V. V. H. Khoa, T. H. Mo,
   "Algebraic Farkas Lemma and Strong Duality for Perturbed Conic Linear Programming",
   arXiv:2601.10390, https://arxiv.org/abs/2601.10390. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Data.EReal.Operations
public import Mathlib.Geometry.Convex.Cone.Dual
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Preliminaries on Dual-Pair Conic Linear Programming (`arXiv:2601.10390v1`, Section 2)

This module sets up the algebraic dual-pair framework, pointed convex cones, inequality- and
equality-form conic linear programs `(\mathcal{P})/(\mathcal{D})` and
`(\mathcal{EP})/(\mathcal{ED})`, their mutual conversions, weak duality, and the auxiliary
primal/dual graphical sets `\mathcal{H}`, `\mathcal{K}`, `\mathcal{H}'`, `\mathcal{K}'` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_10390.DualPair`, `Papers.arxiv_2601_10390.SeparatedDualPair`,
  `SeparatedDualPair.prod`, `realSeparatedDualPair`, `algebraicSeparatedDualPair`.
* `Papers.arxiv_2601_10390.ConicLP`: bundles two separated dual pairs, adjoint operators `A` and
  `adjoint`, pointed convex cones `P` and `Q`, and data `b`, `c`.
* `Papers.arxiv_2601_10390.ConicLP.primalFeasible`, `dualFeasible`, `primalVal`, `dualVal`,
  `primalEpigraphH`, `dualHypographK`, `primalEpigraphH'`, `dualHypographK'`, `auxiliaryB`,
  `zwReal`, `yxReal`.
* `Papers.arxiv_2601_10390.ConicLP.toEqualityForm`,
  `Papers.arxiv_2601_10390.ConicLP.ofEqualityForm`, and conversions of feasible sets and values.
* `Papers.arxiv_2601_10390.ConicLP.weak_duality_mem`, `dualVal_le_primalVal`,
  `finite_of_feasible_nonempty`, `primalVal_eq_sInf_primalEpigraphH`,
  `dualVal_eq_sSup_dualHypographK`, `convex_primalEpigraphH`, `convex_dualHypographK`.

## Source correspondence

`add-motivation-N.tex` (Section 2):
* Eq. (2.1): `ConicLP.adjoint_eq`.
* Eq. (2.2): `ConicLP.bidualConeP`, `ConicLP.bidualConeQ`.
* Eqs. (2.3)–(2.6) and conversions: `ConicLP.primalFeasible`,
  `ConicLP.dualFeasible`, `ConicLP.toEqualityForm`, `ConicLP.ofEqualityForm`.
* Theorem 2.1: `ConicLP.weak_duality_mem`, `ConicLP.dualVal_le_primalVal`,
  `ConicLP.finite_of_feasible_nonempty`.
* Eqs. (2.8)–(2.9) and (2.13): `primalEpigraphH`, `dualHypographK`,
  `primalVal_eq_sInf_primalEpigraphH`, `dualVal_eq_sSup_dualHypographK`, `auxiliaryB`,
  `primalEpigraphH_eq_image_auxiliaryB`, `primalEpigraphH'`, `dualHypographK'`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Pointwise

namespace Papers.arxiv_2601_10390

/-! ### Dual pairs and separated dual pairs -/

/-- A real dual pair `(X, Y)` equipped with a real bilinear pairing `pairing : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ`.
-/
structure DualPair (X Y : Type*) [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] where
  /-- The bilinear pairing `⟨·, ·⟩` on `X × Y`. -/
  pairing : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ

/-- Flipping the arguments of a real dual pair `(X, Y)` gives the dual pair `(Y, X)`. -/
@[expose] def DualPair.flip {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (dp : DualPair X Y) : DualPair Y X where
  pairing := dp.pairing.flip

@[simp, grind =] lemma DualPair.flip_pairing {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (dp : DualPair X Y) :
    dp.flip.pairing = dp.pairing.flip := rfl

/-- A separated real dual pair `(X, Y)` whose bilinear pairing satisfies both separation axioms:
`SeparatingLeft` and `SeparatingRight` (`LinearMap.Nondegenerate`). -/
structure SeparatedDualPair (X Y : Type*) [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] extends DualPair X Y where
  /-- Both separation axioms `(i)` and `(ii)` of `⟨·, ·⟩`. -/
  nondegenerate : pairing.Nondegenerate

/-- Flipping a separated dual pair `(X, Y)` gives a separated dual pair `(Y, X)`. -/
@[expose] def SeparatedDualPair.flip {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (sdp : SeparatedDualPair X Y) : SeparatedDualPair Y X where
  pairing := sdp.pairing.flip
  nondegenerate :=
    ⟨LinearMap.flip_separatingLeft.mpr sdp.nondegenerate.2,
     LinearMap.flip_separatingRight.mpr sdp.nondegenerate.1⟩

@[simp, grind =] lemma SeparatedDualPair.flip_pairing {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (sdp : SeparatedDualPair X Y) :
    sdp.flip.pairing = sdp.pairing.flip := rfl

/-- Left separation axiom for a `SeparatedDualPair`. -/
lemma SeparatedDualPair.eq_zero_of_forall_right {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (sdp : SeparatedDualPair X Y) {x : X}
    (h : ∀ y : Y, sdp.pairing x y = 0) : x = 0 :=
  sdp.nondegenerate.1 x h

/-- Right separation axiom for a `SeparatedDualPair`. -/
lemma SeparatedDualPair.eq_zero_of_forall_left {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (sdp : SeparatedDualPair X Y) {y : Y}
    (h : ∀ x : X, sdp.pairing x y = 0) : y = 0 :=
  sdp.nondegenerate.2 y h

/-- Standard algebraic dual pair `(X, Module.Dual ℝ X)` under the evaluation pairing
`⟨x, f⟩ = f x`. -/
@[expose] def algebraicDualPair (X : Type*) [AddCommGroup X] [Module ℝ X] :
    DualPair X (Module.Dual ℝ X) where
  pairing := Module.Dual.eval ℝ X

@[simp, grind =] lemma algebraicDualPair_pairing {X : Type*} [AddCommGroup X] [Module ℝ X]
    (x : X) (f : Module.Dual ℝ X) :
    (algebraicDualPair X).pairing x f = f x := rfl

/-- Over `ℝ`, `(X, Module.Dual ℝ X)` is a separated dual pair (every real vector space is free,
hence projective, so `Module.Dual.eval` separates points). -/
@[expose] noncomputable def algebraicSeparatedDualPair (X : Type*) [AddCommGroup X] [Module ℝ X] :
    SeparatedDualPair X (Module.Dual ℝ X) where
  pairing := (algebraicDualPair X).pairing
  nondegenerate := by
    have : Module.Free ℝ X := Module.Free.of_divisionRing ℝ X
    exact ⟨LinearMap.SeparatingLeft.eval, fun f hf ↦ LinearMap.ext hf⟩

/-- The scalar separated dual pair `(ℝ, ℝ)` under multiplication `⟨r, β⟩ = r * β`. -/
@[expose] def realSeparatedDualPair : SeparatedDualPair ℝ ℝ where
  pairing := LinearMap.mul ℝ ℝ
  nondegenerate :=
    ⟨fun x hx ↦ by simpa using hx 1, fun y hy ↦ by simpa using hy 1⟩

@[simp, grind =] lemma realSeparatedDualPair_pairing_apply (r β : ℝ) :
    realSeparatedDualPair.pairing r β = r * β := rfl

/-- Product of two separated dual pairs `(X₁, Y₁)` and `(X₂, Y₂)` with sum-of-pairings bilinear
form `⟨(x₁, x₂), (y₁, y₂)⟩ = ⟨x₁, y₁⟩ + ⟨x₂, y₂⟩`. -/
@[expose] def SeparatedDualPair.prod {X₁ Y₁ X₂ Y₂ : Type*}
    [AddCommGroup X₁] [Module ℝ X₁] [AddCommGroup Y₁] [Module ℝ Y₁]
    [AddCommGroup X₂] [Module ℝ X₂] [AddCommGroup Y₂] [Module ℝ Y₂]
    (s₁ : SeparatedDualPair X₁ Y₁) (s₂ : SeparatedDualPair X₂ Y₂) :
    SeparatedDualPair (X₁ × X₂) (Y₁ × Y₂) where
  pairing :=
    { toFun := fun x ↦
        { toFun := fun y ↦ s₁.pairing x.1 y.1 + s₂.pairing x.2 y.2
          map_add' := fun a b ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
          map_smul' := fun r a ↦ by
            simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]
            ring }
      map_add' := fun a b ↦ DFunLike.ext _ _ fun y ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.add_apply]
        ring
      map_smul' := fun r a ↦ DFunLike.ext _ _ fun y ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  nondegenerate := by
    constructor
    · rintro ⟨x₁, x₂⟩ h
      exact Prod.ext (s₁.eq_zero_of_forall_right fun y₁ ↦ by simpa using h (y₁, 0))
        (s₂.eq_zero_of_forall_right fun y₂ ↦ by simpa using h (0, y₂))
    · rintro ⟨y₁, y₂⟩ h
      exact Prod.ext (s₁.eq_zero_of_forall_left fun x₁ ↦ by simpa using h (x₁, 0))
        (s₂.eq_zero_of_forall_left fun x₂ ↦ by simpa using h (0, x₂))

@[simp, grind =] lemma SeparatedDualPair.prod_pairing_apply {X₁ Y₁ X₂ Y₂ : Type*}
    [AddCommGroup X₁] [Module ℝ X₁] [AddCommGroup Y₁] [Module ℝ Y₁]
    [AddCommGroup X₂] [Module ℝ X₂] [AddCommGroup Y₂] [Module ℝ Y₂]
    (s₁ : SeparatedDualPair X₁ Y₁) (s₂ : SeparatedDualPair X₂ Y₂)
    (x : X₁ × X₂) (y : Y₁ × Y₂) :
    (s₁.prod s₂).pairing x y = s₁.pairing x.1 y.1 + s₂.pairing x.2 y.2 := rfl

/-- In any separated dual pair `(X, Y)`, the zero cone `⊥ = {0}` equals its bidual cone. -/
theorem SeparatedDualPair.bidual_bot_eq_bot {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (sdp : SeparatedDualPair X Y) :
    (PointedCone.dual sdp.pairing.flip
      (PointedCone.dual sdp.pairing ((⊥ : PointedCone ℝ X) : Set X) : Set Y) : Set X) =
        ((⊥ : PointedCone ℝ X) : Set X) := by
  refine Subset.antisymm (fun x hx ↦ ?_) PointedCone.subset_dual_dual
  change x = 0
  refine sdp.eq_zero_of_forall_right fun y ↦ le_antisymm ?_ ?_
  · have hy : -y ∈ PointedCone.dual sdp.pairing ((⊥ : PointedCone ℝ X) : Set X) := by
      intro v hv
      change v = 0 at hv
      simp [hv]
    have h := hx hy
    change 0 ≤ sdp.pairing x (-y) at h
    simpa using h
  · exact hx fun v hv ↦ by change v = 0 at hv; simp [hv]

/-! ### Dual-pair conic linear programming setup -/

/-- A conic linear programming problem pair `(\mathcal{P})` and `(\mathcal{D})` over separated
dual pairs `(X, Y)` and `(Z, W)`, with cones `P ⊆ X`, `Q ⊆ Z`, adjoint linear maps `A : X → Z`
and `adjoint : W → Y`, and problem data `b ∈ Z`, `c ∈ Y`. -/
structure ConicLP (X Y Z W : Type*) [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    [AddCommGroup W] [Module ℝ W] where
  /-- Separated dual pair `(X, Y)`. -/
  xy : SeparatedDualPair X Y
  /-- Separated dual pair `(Z, W)`. -/
  zw : SeparatedDualPair Z W
  /-- Primal linear operator `A : X →ₗ[ℝ] Z`. -/
  A : X →ₗ[ℝ] Z
  /-- Adjoint operator `A^* : W →ₗ[ℝ] Y`. -/
  adjoint : W →ₗ[ℝ] Y
  /-- Adjointness relation `⟨x, A^* w⟩ = ⟨A x, w⟩`. -/
  adjoint_spec : ∀ (x : X) (w : W), xy.pairing x (adjoint w) = zw.pairing (A x) w
  /-- Primal convex cone `P ⊆ X`. -/
  P : PointedCone ℝ X
  /-- Constraint convex cone `Q ⊆ Z`. -/
  Q : PointedCone ℝ Z
  /-- Right-hand side `b ∈ Z`. -/
  b : Z
  /-- Objective vector `c ∈ Y`. -/
  c : Y

namespace ConicLP

section Basic

variable {X Y Z W : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup Z] [Module ℝ Z] [AddCommGroup W] [Module ℝ W]
  (lp : ConicLP X Y Z W)

/-- The adjoint relation in the order `⟨x, A^* w⟩ = ⟨A x, w⟩`. -/
lemma adjoint_eq (x : X) (w : W) :
    lp.xy.pairing x (lp.adjoint w) = lp.zw.pairing (lp.A x) w :=
  lp.adjoint_spec x w

/-- The positive dual cone `P^* ⊆ Y`. -/
@[expose] def dualConeP : PointedCone ℝ Y := PointedCone.dual lp.xy.pairing (lp.P : Set X)

/-- The positive bidual cone `P^{**} ⊆ X`. -/
@[expose] def bidualConeP : PointedCone ℝ X :=
  PointedCone.dual lp.xy.pairing.flip (lp.dualConeP : Set Y)

/-- The positive dual cone `Q^* ⊆ W`. -/
@[expose] def dualConeQ : PointedCone ℝ W := PointedCone.dual lp.zw.pairing (lp.Q : Set Z)

/-- The positive bidual cone `Q^{**} ⊆ Z`. -/
@[expose] def bidualConeQ : PointedCone ℝ Z :=
  PointedCone.dual lp.zw.pairing.flip (lp.dualConeQ : Set W)

lemma dualConeP_def : lp.dualConeP = PointedCone.dual lp.xy.pairing (lp.P : Set X) := rfl
lemma bidualConeP_def :
    lp.bidualConeP = PointedCone.dual lp.xy.pairing.flip (lp.dualConeP : Set Y) := rfl
lemma dualConeQ_def : lp.dualConeQ = PointedCone.dual lp.zw.pairing (lp.Q : Set Z) := rfl
lemma bidualConeQ_def :
    lp.bidualConeQ = PointedCone.dual lp.zw.pairing.flip (lp.dualConeQ : Set W) := rfl

@[simp, grind =] lemma mem_dualConeP_iff {y : Y} :
    y ∈ lp.dualConeP ↔ ∀ x ∈ lp.P, 0 ≤ lp.xy.pairing x y :=
  PointedCone.mem_dual

@[simp, grind =] lemma mem_bidualConeP_iff {x : X} :
    x ∈ lp.bidualConeP ↔ ∀ y ∈ lp.dualConeP, 0 ≤ lp.xy.pairing x y :=
  PointedCone.mem_dual

@[simp, grind =] lemma mem_dualConeQ_iff {w : W} :
    w ∈ lp.dualConeQ ↔ ∀ z ∈ lp.Q, 0 ≤ lp.zw.pairing z w :=
  PointedCone.mem_dual

@[simp, grind =] lemma mem_bidualConeQ_iff {z : Z} :
    z ∈ lp.bidualConeQ ↔ ∀ w ∈ lp.dualConeQ, 0 ≤ lp.zw.pairing z w :=
  PointedCone.mem_dual

/-- Primal feasible set `F(\mathcal{P}) := {x ∈ P | A x - b ∈ Q}`. -/
@[expose] def primalFeasible : Set X := {x : X | x ∈ lp.P ∧ lp.A x - lp.b ∈ lp.Q}

lemma primalFeasible_def :
    lp.primalFeasible = {x : X | x ∈ lp.P ∧ lp.A x - lp.b ∈ lp.Q} := rfl

@[simp, grind =] lemma mem_primalFeasible_iff {x : X} :
    x ∈ lp.primalFeasible ↔ x ∈ lp.P ∧ lp.A x - lp.b ∈ lp.Q := .rfl

/-- Dual feasible set `F(\mathcal{D}) := {w ∈ Q^* | -A^* w + c ∈ P^*}`. -/
@[expose] def dualFeasible : Set W :=
  {w : W | w ∈ lp.dualConeQ ∧ -lp.adjoint w + lp.c ∈ lp.dualConeP}

lemma dualFeasible_def :
    lp.dualFeasible = {w : W | w ∈ lp.dualConeQ ∧ -lp.adjoint w + lp.c ∈ lp.dualConeP} := rfl

@[simp, grind =] lemma mem_dualFeasible_iff {w : W} :
    w ∈ lp.dualFeasible ↔ w ∈ lp.dualConeQ ∧ -lp.adjoint w + lp.c ∈ lp.dualConeP := .rfl

/-- Primal optimal value `val(\mathcal{P}) := inf {⟨x, c⟩ | x ∈ F(\mathcal{P})}` in `EReal`. -/
@[expose] noncomputable def primalVal : EReal :=
  sInf ((fun x : X ↦ (lp.xy.pairing x lp.c : EReal)) '' lp.primalFeasible)

/-- Dual optimal value `val(\mathcal{D}) := sup {⟨b, w⟩ | w ∈ F(\mathcal{D})}` in `EReal`. -/
@[expose] noncomputable def dualVal : EReal :=
  sSup ((fun w : W ↦ (lp.zw.pairing lp.b w : EReal)) '' lp.dualFeasible)

lemma primalVal_def :
    lp.primalVal =
      sInf ((fun x : X ↦ (lp.xy.pairing x lp.c : EReal)) '' lp.primalFeasible) := rfl

lemma dualVal_def :
    lp.dualVal =
      sSup ((fun w : W ↦ (lp.zw.pairing lp.b w : EReal)) '' lp.dualFeasible) := rfl

/-- Primal optimality predicate for `(\mathcal{P})`: `x ∈ F(\mathcal{P})` minimizes `⟨·, c⟩`. -/
@[expose] def IsPrimalOptimal (x : X) : Prop :=
  x ∈ lp.primalFeasible ∧ ∀ x' ∈ lp.primalFeasible, lp.xy.pairing x lp.c ≤ lp.xy.pairing x' lp.c

/-- Dual optimality predicate for `(\mathcal{D})`: `w ∈ F(\mathcal{D})` maximizes `⟨b, ·⟩`. -/
@[expose] def IsDualOptimal (w : W) : Prop :=
  w ∈ lp.dualFeasible ∧ ∀ w' ∈ lp.dualFeasible, lp.zw.pairing lp.b w' ≤ lp.zw.pairing lp.b w

@[simp, grind =] lemma isPrimalOptimal_iff {x : X} :
    lp.IsPrimalOptimal x ↔
      x ∈ lp.primalFeasible ∧
        ∀ x' ∈ lp.primalFeasible, lp.xy.pairing x lp.c ≤ lp.xy.pairing x' lp.c := .rfl

@[simp, grind =] lemma isDualOptimal_iff {w : W} :
    lp.IsDualOptimal w ↔
      w ∈ lp.dualFeasible ∧
        ∀ w' ∈ lp.dualFeasible, lp.zw.pairing lp.b w' ≤ lp.zw.pairing lp.b w := .rfl

theorem convex_primalFeasible : Convex ℝ lp.primalFeasible := by
  rintro x₁ ⟨hx₁, hAx₁⟩ x₂ ⟨hx₂, hAx₂⟩ u v hu hv huv
  refine ⟨lp.P.convex hx₁ hx₂ hu hv huv, ?_⟩
  have hcomb : lp.A (u • x₁ + v • x₂) - lp.b =
      u • (lp.A x₁ - lp.b) + v • (lp.A x₂ - lp.b) := by
    rw [map_add, map_smul, map_smul]
    conv_lhs => rw [← show (u + v) • lp.b = lp.b by rw [huv, one_smul]]
    module
  rw [hcomb]
  exact lp.Q.convex hAx₁ hAx₂ hu hv huv

theorem convex_dualFeasible : Convex ℝ lp.dualFeasible := by
  rintro w₁ ⟨hw₁, hAw₁⟩ w₂ ⟨hw₂, hAw₂⟩ u v hu hv huv
  refine ⟨lp.dualConeQ.convex hw₁ hw₂ hu hv huv, ?_⟩
  have hcomb : -lp.adjoint (u • w₁ + v • w₂) + lp.c =
      u • (-lp.adjoint w₁ + lp.c) + v • (-lp.adjoint w₂ + lp.c) := by
    rw [map_add, map_smul, map_smul]
    conv_lhs => rw [← show (u + v) • lp.c = lp.c by rw [huv, one_smul]]
    module
  rw [hcomb]
  exact lp.dualConeP.convex hAw₁ hAw₂ hu hv huv

/-! ### Weak duality -/

/-- Exact duality-gap identity `⟨x, c⟩ - ⟨b, w⟩ = ⟨Ax - b, w⟩ + ⟨x, -A^* w + c⟩`. -/
theorem duality_gap_eq (x : X) (w : W) :
    lp.xy.pairing x lp.c - lp.zw.pairing lp.b w =
      lp.zw.pairing (lp.A x - lp.b) w + lp.xy.pairing x (-lp.adjoint w + lp.c) := by
  rw [map_sub, LinearMap.sub_apply, (lp.xy.pairing x).map_add, (lp.xy.pairing x).map_neg,
    lp.adjoint_spec x w]
  ring

/-- Pointwise weak duality: for every primal feasible `x` and dual feasible `w`,
`⟨b, w⟩ ≤ ⟨x, c⟩`. -/
theorem weak_duality_mem {x : X} {w : W}
    (hx : x ∈ lp.primalFeasible) (hw : w ∈ lp.dualFeasible) :
    lp.zw.pairing lp.b w ≤ lp.xy.pairing x lp.c := by
  have h1 : 0 ≤ lp.zw.pairing (lp.A x - lp.b) w :=
    (lp.mem_dualConeQ_iff.mp hw.1) (lp.A x - lp.b) hx.2
  have h2 : 0 ≤ lp.xy.pairing x (-lp.adjoint w + lp.c) :=
    (lp.mem_dualConeP_iff.mp hw.2) x hx.1
  linarith [lp.duality_gap_eq x w]

/-- Unconditional weak duality: `val(\mathcal{D}) ≤ val(\mathcal{P})` in `EReal`. -/
theorem dualVal_le_primalVal : lp.dualVal ≤ lp.primalVal :=
  sSup_le fun _ ⟨w, hw, hweq⟩ ↦ le_sInf fun _ ⟨x, hx, hxeq⟩ ↦ by
    rw [← hweq, ← hxeq]
    exact EReal.coe_le_coe_iff.mpr (lp.weak_duality_mem hx hw)

/-- If both `(\mathcal{P})` and `(\mathcal{D})` are consistent (`F(\mathcal{P})` and
`F(\mathcal{D})` nonempty), then both optimal values `val(\mathcal{P})` and `val(\mathcal{D})` are
finite (`⊥ < · < ⊤`). -/
theorem finite_of_feasible_nonempty
    (hP : lp.primalFeasible.Nonempty) (hD : lp.dualFeasible.Nonempty) :
    ⊥ < lp.dualVal ∧ lp.dualVal ≤ lp.primalVal ∧ lp.primalVal < ⊤ := by
  obtain ⟨x, hx⟩ := hP
  obtain ⟨w, hw⟩ := hD
  have hbot : ⊥ < lp.dualVal :=
    (EReal.bot_lt_coe (lp.zw.pairing lp.b w)).trans_le (le_sSup (Set.mem_image_of_mem _ hw))
  have htop : lp.primalVal < ⊤ :=
    (sInf_le (Set.mem_image_of_mem _ hx)).trans_lt (EReal.coe_lt_top (lp.xy.pairing x lp.c))
  exact ⟨hbot, lp.dualVal_le_primalVal, htop⟩

lemma primalVal_lt_top_of_nonempty (hP : lp.primalFeasible.Nonempty) : lp.primalVal < ⊤ :=
  let ⟨_, hx⟩ := hP
  (sInf_le (Set.mem_image_of_mem (fun x : X ↦ (lp.xy.pairing x lp.c : EReal)) hx)).trans_lt
    (EReal.coe_lt_top _)

lemma bot_lt_primalVal_of_dualFeasible_nonempty (hD : lp.dualFeasible.Nonempty) :
    ⊥ < lp.primalVal :=
  let ⟨w, hw⟩ := hD
  ((EReal.bot_lt_coe (lp.zw.pairing lp.b w)).trans_le
    (le_sSup (Set.mem_image_of_mem
      (fun w : W ↦ (lp.zw.pairing lp.b w : EReal)) hw))).trans_le
    lp.dualVal_le_primalVal

lemma dualVal_lt_top_of_primalFeasible_nonempty (hP : lp.primalFeasible.Nonempty) :
    lp.dualVal < ⊤ :=
  lp.dualVal_le_primalVal.trans_lt (lp.primalVal_lt_top_of_nonempty hP)

lemma bot_lt_dualVal_of_nonempty (hD : lp.dualFeasible.Nonempty) : ⊥ < lp.dualVal :=
  let ⟨_, hw⟩ := hD
  (EReal.bot_lt_coe _).trans_le
    (le_sSup (Set.mem_image_of_mem (fun w : W ↦ (lp.zw.pairing lp.b w : EReal)) hw))

lemma le_primalVal_iff {r : EReal} :
    r ≤ lp.primalVal ↔ ∀ x ∈ lp.primalFeasible, r ≤ (lp.xy.pairing x lp.c : EReal) := by
  rw [primalVal_def, le_sInf_iff, Set.forall_mem_image]

lemma dualVal_le_iff {r : EReal} :
    lp.dualVal ≤ r ↔ ∀ w ∈ lp.dualFeasible, (lp.zw.pairing lp.b w : EReal) ≤ r := by
  rw [dualVal_def, sSup_le_iff, Set.forall_mem_image]

lemma isPrimalOptimal_iff_primalVal_eq {x : X} :
    lp.IsPrimalOptimal x ↔
      x ∈ lp.primalFeasible ∧ lp.primalVal = (lp.xy.pairing x lp.c : EReal) := by
  rw [isPrimalOptimal_iff]
  refine ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, le_antisymm (sInf_le (Set.mem_image_of_mem _ hx))
      (lp.le_primalVal_iff.mpr fun x' hx' ↦ EReal.coe_le_coe_iff.mpr (hle x' hx'))⟩,
    fun ⟨hx, heq⟩ ↦ ⟨hx, fun x' hx' ↦
      EReal.coe_le_coe_iff.mp (heq ▸ sInf_le (Set.mem_image_of_mem _ hx'))⟩⟩

lemma isDualOptimal_iff_dualVal_eq {w : W} :
    lp.IsDualOptimal w ↔ w ∈ lp.dualFeasible ∧ lp.dualVal = (lp.zw.pairing lp.b w : EReal) := by
  rw [isDualOptimal_iff]
  refine ⟨fun ⟨hw, hle⟩ ↦ ⟨hw, le_antisymm
      (lp.dualVal_le_iff.mpr fun w' hw' ↦ EReal.coe_le_coe_iff.mpr (hle w' hw'))
      (le_sSup (Set.mem_image_of_mem _ hw))⟩,
    fun ⟨hw, heq⟩ ↦ ⟨hw, fun w' hw' ↦
      EReal.coe_le_coe_iff.mp (heq ▸ le_sSup (Set.mem_image_of_mem _ hw'))⟩⟩

/-! ### Auxiliary sets `H`, `K`, `H'`, `K'`, `B`, and product dual pairs -/

/-- Product separated dual pair `(Z × ℝ, W × ℝ)` with pairing
`⟨(z, r), (w, β)⟩ = ⟨z, w⟩ + r * β`. -/
@[expose] def zwReal : SeparatedDualPair (Z × ℝ) (W × ℝ) := lp.zw.prod realSeparatedDualPair

@[simp, grind =] lemma zwReal_pairing_apply (zr : Z × ℝ) (wβ : W × ℝ) :
    lp.zwReal.pairing zr wβ = lp.zw.pairing zr.1 wβ.1 + zr.2 * wβ.2 := rfl

/-- Product separated dual pair `(Y × ℝ, X × ℝ)` with pairing
`⟨(y, r), (x, β)⟩ = ⟨x, y⟩ + r * β`. -/
@[expose] def yxReal : SeparatedDualPair (Y × ℝ) (X × ℝ) := lp.xy.flip.prod realSeparatedDualPair

@[simp, grind =] lemma yxReal_pairing_apply (yr : Y × ℝ) (xβ : X × ℝ) :
    lp.yxReal.pairing yr xβ = lp.xy.pairing xβ.1 yr.1 + yr.2 * xβ.2 := by
  simp [yxReal]

/-- Auxiliary set `\mathcal{H} ⊆ Z × ℝ`: `⋃ x ∈ P, (Ax - b - Q) × [⟨x, c⟩, ∞)`. -/
@[expose] def primalEpigraphH : Set (Z × ℝ) :=
  {p : Z × ℝ | ∃ x ∈ lp.P, ∃ q ∈ lp.Q, lp.A x - lp.b - q = p.1 ∧ lp.xy.pairing x lp.c ≤ p.2}

lemma primalEpigraphH_def :
    lp.primalEpigraphH =
      {p : Z × ℝ |
        ∃ x ∈ lp.P, ∃ q ∈ lp.Q, lp.A x - lp.b - q = p.1 ∧ lp.xy.pairing x lp.c ≤ p.2} := rfl

@[simp, grind =] lemma mem_primalEpigraphH_iff {p : Z × ℝ} :
    p ∈ lp.primalEpigraphH ↔
      ∃ x ∈ lp.P, ∃ q ∈ lp.Q, lp.A x - lp.b - q = p.1 ∧ lp.xy.pairing x lp.c ≤ p.2 := .rfl

/-- Union-of-products representation of `\mathcal{H}`. -/
theorem primalEpigraphH_eq_iUnion :
    lp.primalEpigraphH =
      ⋃ x ∈ lp.P, ((fun q ↦ lp.A x - lp.b - q) '' (lp.Q : Set Z)) ×ˢ
        Set.Ici (lp.xy.pairing x lp.c) := by
  ext ⟨z, r⟩
  simp only [mem_primalEpigraphH_iff, mem_iUnion, mem_prod, mem_image, SetLike.mem_coe, mem_Ici,
    exists_prop]
  exact ⟨fun ⟨x, hx, q, hq, hz, hr⟩ ↦ ⟨x, hx, ⟨q, hq, hz⟩, hr⟩,
    fun ⟨x, hx, ⟨q, hq, hz⟩, hr⟩ ↦ ⟨x, hx, q, hq, hz, hr⟩⟩

/-- Auxiliary set `\mathcal{K} ⊆ Y × ℝ`: `⋃ w ∈ Q^*, (-A^* w + c - P^*) × (-∞, ⟨b, w⟩]`. -/
@[expose] def dualHypographK : Set (Y × ℝ) :=
  {p : Y × ℝ |
    ∃ w ∈ lp.dualConeQ, ∃ y ∈ lp.dualConeP, -lp.adjoint w + lp.c - y = p.1 ∧
      p.2 ≤ lp.zw.pairing lp.b w}

lemma dualHypographK_def :
    lp.dualHypographK =
      {p : Y × ℝ |
        ∃ w ∈ lp.dualConeQ, ∃ y ∈ lp.dualConeP, -lp.adjoint w + lp.c - y = p.1 ∧
          p.2 ≤ lp.zw.pairing lp.b w} := rfl

@[simp, grind =] lemma mem_dualHypographK_iff {p : Y × ℝ} :
    p ∈ lp.dualHypographK ↔
      ∃ w ∈ lp.dualConeQ, ∃ y ∈ lp.dualConeP, -lp.adjoint w + lp.c - y = p.1 ∧
        p.2 ≤ lp.zw.pairing lp.b w := .rfl

/-- Union-of-products representation of `\mathcal{K}`. -/
theorem dualHypographK_eq_iUnion :
    lp.dualHypographK =
      ⋃ w ∈ lp.dualConeQ, ((fun y ↦ -lp.adjoint w + lp.c - y) '' (lp.dualConeP : Set Y)) ×ˢ
        Set.Iic (lp.zw.pairing lp.b w) := by
  ext ⟨y, r⟩
  simp only [mem_dualHypographK_iff, mem_iUnion, mem_prod, mem_image, SetLike.mem_coe, mem_Iic,
    exists_prop]
  exact ⟨fun ⟨w, hw, p, hp, hy, hr⟩ ↦ ⟨w, hw, ⟨p, hp, hy⟩, hr⟩,
    fun ⟨w, hw, ⟨p, hp, hy⟩, hr⟩ ↦ ⟨w, hw, p, hp, hy, hr⟩⟩

/-- Zero-slice representation `val(\mathcal{P}) = inf {r ∈ ℝ | (0_Z, r) ∈ \mathcal{H}}`. -/
theorem primalVal_eq_sInf_primalEpigraphH :
    lp.primalVal = sInf ((fun r : ℝ ↦ (r : EReal)) '' {r : ℝ | (0, r) ∈ lp.primalEpigraphH}) := by
  rw [primalVal_def]
  refine le_antisymm ?_ ?_
  · refine le_sInf fun _ ⟨r, hr, hreq⟩ ↦ ?_
    subst hreq
    obtain ⟨x, hx, q, hq, hAx, hrx⟩ := hr
    have hxfeas : x ∈ lp.primalFeasible := ⟨hx, by
      have : lp.A x - lp.b = q := sub_eq_zero.mp hAx
      rwa [this]⟩
    exact (sInf_le (Set.mem_image_of_mem _ hxfeas)).trans (EReal.coe_le_coe_iff.mpr hrx)
  · refine le_sInf fun _ ⟨x, hx, hxeq⟩ ↦ ?_
    subst hxeq
    refine sInf_le (Set.mem_image_of_mem (fun r : ℝ ↦ (r : EReal)) ?_)
    exact ⟨x, hx.1, lp.A x - lp.b, hx.2, sub_self _, le_rfl⟩

/-- Zero-slice representation `val(\mathcal{D}) = sup {r ∈ ℝ | (0_Y, r) ∈ \mathcal{K}}`. -/
theorem dualVal_eq_sSup_dualHypographK :
    lp.dualVal = sSup ((fun r : ℝ ↦ (r : EReal)) '' {r : ℝ | (0, r) ∈ lp.dualHypographK}) := by
  rw [dualVal_def]
  refine le_antisymm ?_ ?_
  · refine sSup_le fun _ ⟨w, hw, hweq⟩ ↦ ?_
    subst hweq
    refine le_sSup (Set.mem_image_of_mem (fun r : ℝ ↦ (r : EReal)) ?_)
    exact ⟨w, hw.1, -lp.adjoint w + lp.c, hw.2, sub_self _, le_rfl⟩
  · refine sSup_le fun _ ⟨r, hr, hreq⟩ ↦ ?_
    subst hreq
    obtain ⟨w, hw, y, hy, hAw, hrw⟩ := hr
    have hwfeas : w ∈ lp.dualFeasible := ⟨hw, by
      have : -lp.adjoint w + lp.c = y := sub_eq_zero.mp hAw
      rwa [this]⟩
    exact (EReal.coe_le_coe_iff.mpr hrw).trans (le_sSup (Set.mem_image_of_mem _ hwfeas))

/-- Linear map `B(x, z, α) := (A x - z, ⟨x, c⟩ + α)` generating `\mathcal{H}`. -/
@[expose] def auxiliaryB : (X × Z × ℝ) →ₗ[ℝ] (Z × ℝ) where
  toFun p := (lp.A p.1 - p.2.1, lp.xy.pairing p.1 lp.c + p.2.2)
  map_add' a b := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
    · simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring
  map_smul' r a := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply]; module
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      ring

@[simp, grind =] lemma auxiliaryB_apply (x : X) (z : Z) (a : ℝ) :
    lp.auxiliaryB (x, z, a) = (lp.A x - z, lp.xy.pairing x lp.c + a) := rfl

/-- Affine-image representation `\mathcal{H} = B(P × Q × ℝ₊) - {(b, 0)}`. -/
theorem primalEpigraphH_eq_image_auxiliaryB :
    lp.primalEpigraphH =
      (-lp.b, (0 : ℝ)) +ᵥ
        (lp.auxiliaryB '' ((lp.P : Set X) ×ˢ ((lp.Q : Set Z) ×ˢ Set.Ici (0 : ℝ)))) := by
  ext ⟨z, r⟩
  simp only [mem_primalEpigraphH_iff, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg,
    Prod.neg_mk, neg_zero, Prod.mk_add_mk, mem_image, mem_prod, SetLike.mem_coe,
    mem_Ici, Prod.exists, auxiliaryB_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, q, hq, hz, hr⟩
    refine ⟨x, q, r - lp.xy.pairing x lp.c, ⟨hx, hq, sub_nonneg.mpr hr⟩, ?_, ?_⟩
    · calc lp.A x - q = (lp.A x - lp.b - q) + lp.b := by abel
        _ = z + lp.b := by rw [hz]
        _ = lp.b + z := add_comm _ _
    · ring
  · rintro ⟨x, q, a, ⟨hx, hq, ha⟩, hz, hr⟩
    refine ⟨x, hx, q, hq, ?_, ?_⟩
    · calc lp.A x - lp.b - q = (lp.A x - q) - lp.b := by abel
        _ = (lp.b + z) - lp.b := by rw [hz]
        _ = z := add_sub_cancel_left lp.b z
    · linarith

/-- `(-b - q, 0) ∈ \mathcal{H}` for all `q ∈ Q`, so `\mathcal{H}` is nonempty. -/
lemma neg_b_sub_mem_primalEpigraphH {q : Z} (hq : q ∈ lp.Q) :
    (-lp.b - q, (0 : ℝ)) ∈ lp.primalEpigraphH :=
  ⟨0, lp.P.zero_mem, q, hq, by simp, by simp⟩

lemma primalEpigraphH_nonempty : lp.primalEpigraphH.Nonempty :=
  ⟨(-lp.b, 0), by simpa using lp.neg_b_sub_mem_primalEpigraphH lp.Q.zero_mem⟩

/-- Convexity of the primal auxiliary set `\mathcal{H}`. -/
theorem convex_primalEpigraphH : Convex ℝ lp.primalEpigraphH := by
  rw [lp.primalEpigraphH_eq_image_auxiliaryB]
  exact ((lp.P.convex.prod (lp.Q.convex.prod (convex_Ici 0))).linear_image
    lp.auxiliaryB).vadd _

/-- `(c - y, 0) ∈ \mathcal{K}` for all `y ∈ P^*`, so `\mathcal{K}` is nonempty. -/
lemma c_sub_mem_dualHypographK {y : Y} (hy : y ∈ lp.dualConeP) :
    (lp.c - y, (0 : ℝ)) ∈ lp.dualHypographK :=
  ⟨0, lp.dualConeQ.zero_mem, y, hy, by simp, by simp⟩

lemma dualHypographK_nonempty : lp.dualHypographK.Nonempty :=
  ⟨(lp.c, 0), by simpa using lp.c_sub_mem_dualHypographK lp.dualConeP.zero_mem⟩

/-- Convexity of the dual auxiliary set `\mathcal{K}`. -/
theorem convex_dualHypographK : Convex ℝ lp.dualHypographK := by
  rintro p₁ ⟨w₁, hw₁, y₁, hy₁, hp₁, hr₁⟩ p₂ ⟨w₂, hw₂, y₂, hy₂, hp₂, hr₂⟩ a b ha hb hab
  refine ⟨a • w₁ + b • w₂, lp.dualConeQ.convex hw₁ hw₂ ha hb hab,
    a • y₁ + b • y₂, lp.dualConeP.convex hy₁ hy₂ ha hb hab, ?_, ?_⟩
  · have hbadd : (a + b) • lp.c = lp.c := by rw [hab, one_smul]
    calc -lp.adjoint (a • w₁ + b • w₂) + lp.c - (a • y₁ + b • y₂)
        = a • (-lp.adjoint w₁ + lp.c - y₁) + b • (-lp.adjoint w₂ + lp.c - y₂) := by
          rw [map_add, map_smul, map_smul]
          conv_lhs => rw [← hbadd]
          module
      _ = a • p₁.1 + b • p₂.1 := by rw [hp₁, hp₂]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, map_add, map_smul]
    nlinarith [mul_le_mul_of_nonneg_left hr₁ ha, mul_le_mul_of_nonneg_left hr₂ hb]

/-- Translated auxiliary set `\mathcal{H}' := \mathcal{H} + \{(b, 0)\}`. -/
@[expose] def primalEpigraphH' : Set (Z × ℝ) :=
  {p : Z × ℝ | ∃ x ∈ lp.P, ∃ q ∈ lp.Q, lp.A x - q = p.1 ∧ lp.xy.pairing x lp.c ≤ p.2}

/-- Translated auxiliary set `\mathcal{K}' := \mathcal{K} - \{(c, 0)\}`. -/
@[expose] def dualHypographK' : Set (Y × ℝ) :=
  {p : Y × ℝ |
    ∃ w ∈ lp.dualConeQ, ∃ y ∈ lp.dualConeP, -lp.adjoint w - y = p.1 ∧
      p.2 ≤ lp.zw.pairing lp.b w}

theorem primalEpigraphH'_eq_vadd :
    lp.primalEpigraphH' = (lp.b, (0 : ℝ)) +ᵥ lp.primalEpigraphH := by
  ext ⟨z, r⟩
  simp only [primalEpigraphH', mem_ofPred_eq, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    Prod.neg_mk, neg_zero, Prod.mk_add_mk, mem_primalEpigraphH_iff]
  constructor <;> rintro ⟨x, hx, q, hq, hz, hr⟩ <;> refine ⟨x, hx, q, hq, ?_, ?_⟩
  · calc lp.A x - lp.b - q = (lp.A x - q) - lp.b := by abel
      _ = z - lp.b := by rw [hz]
      _ = -lp.b + z := by abel
  · linarith
  · calc lp.A x - q = (lp.A x - lp.b - q) + lp.b := by abel
      _ = (-lp.b + z) + lp.b := by rw [hz]
      _ = z := by abel
  · linarith

theorem dualHypographK'_eq_vadd :
    lp.dualHypographK' = (-lp.c, (0 : ℝ)) +ᵥ lp.dualHypographK := by
  ext ⟨y, r⟩
  simp only [dualHypographK', mem_ofPred_eq, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    Prod.neg_mk, neg_neg, neg_zero, Prod.mk_add_mk, mem_dualHypographK_iff]
  constructor <;> rintro ⟨w, hw, p, hp, hy, hr⟩ <;> refine ⟨w, hw, p, hp, ?_, ?_⟩
  · calc -lp.adjoint w + lp.c - p = (-lp.adjoint w - p) + lp.c := by abel
      _ = y + lp.c := by rw [hy]
      _ = lp.c + y := by abel
  · linarith
  · calc -lp.adjoint w - p = (-lp.adjoint w + lp.c - p) - lp.c := by abel
      _ = (lp.c + y) - lp.c := by rw [hy]
      _ = y := by abel
  · linarith

/-! ### Mutual conversion between inequality form `(P)/(D)` and equality form `(EP)/(ED)` -/

/-- Equality-form primal feasible set `F(\mathcal{EP}) := {x ∈ P | Ax - b = 0}`. -/
@[expose] def eqPrimalFeasible : Set X := {x : X | x ∈ lp.P ∧ lp.A x - lp.b = 0}

/-- Equality-form dual feasible set `F(\mathcal{ED}) := {w ∈ W | -A^* w + c ∈ P^*}`. -/
@[expose] def eqDualFeasible : Set W := {w : W | -lp.adjoint w + lp.c ∈ lp.dualConeP}

/-- View an equality-constrained conic LP `(EP)/(ED)` as an inequality-constrained problem by
taking `Q = ⊥` (`{0}`). -/
@[expose] def ofEqualityForm (xy : SeparatedDualPair X Y) (zw : SeparatedDualPair Z W)
    (A : X →ₗ[ℝ] Z) (A_adj : W →ₗ[ℝ] Y)
    (hadj : ∀ x w, xy.pairing x (A_adj w) = zw.pairing (A x) w)
    (P : PointedCone ℝ X) (b : Z) (c : Y) : ConicLP X Y Z W where
  xy := xy
  zw := zw
  A := A
  adjoint := A_adj
  adjoint_spec := hadj
  P := P
  Q := ⊥
  b := b
  c := c

@[simp] lemma ofEqualityForm_primalFeasible (xy : SeparatedDualPair X Y)
    (zw : SeparatedDualPair Z W) (A : X →ₗ[ℝ] Z) (A_adj : W →ₗ[ℝ] Y)
    (hadj : ∀ x w, xy.pairing x (A_adj w) = zw.pairing (A x) w)
    (P : PointedCone ℝ X) (b : Z) (c : Y) :
    (ofEqualityForm xy zw A A_adj hadj P b c).primalFeasible =
      {x : X | x ∈ P ∧ A x - b = 0} := rfl

@[simp] lemma ofEqualityForm_dualFeasible (xy : SeparatedDualPair X Y)
    (zw : SeparatedDualPair Z W) (A : X →ₗ[ℝ] Z) (A_adj : W →ₗ[ℝ] Y)
    (hadj : ∀ x w, xy.pairing x (A_adj w) = zw.pairing (A x) w)
    (P : PointedCone ℝ X) (b : Z) (c : Y) :
    (ofEqualityForm xy zw A A_adj hadj P b c).dualFeasible =
      {w : W | -A_adj w + c ∈ PointedCone.dual xy.pairing (P : Set X)} := by
  ext w
  simp [ofEqualityForm, mem_dualFeasible_iff, mem_dualConeQ_iff, mem_dualConeP_iff]

/-- Separated product dual pair `(X × Z, Y × W)` with pairing
`⟨(x, z), (y, w)⟩ = ⟨x, y⟩ + ⟨z, w⟩`. -/
@[expose] def prodSeparatedDualPair : SeparatedDualPair (X × Z) (Y × W) := lp.xy.prod lp.zw

/-- Convert an inequality-form program `(\mathcal{P})/(\mathcal{D})` into an equality-form
program by replacing `X` with `X × Z`, `P` with `P × Q`, `A` with `(x, z) ↦ Ax - z`, and `c`
with `(c, 0)`. -/
@[expose] def toEqualityForm : ConicLP (X × Z) (Y × W) Z W where
  xy := lp.prodSeparatedDualPair
  zw := lp.zw
  A :=
    { toFun := fun xz ↦ lp.A xz.1 - xz.2
      map_add' := fun a b ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
      map_smul' := fun r a ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply]; module }
  adjoint :=
    { toFun := fun w ↦ (lp.adjoint w, -w)
      map_add' := fun a b ↦ by simp only [map_add, neg_add, Prod.mk_add_mk]
      map_smul' := fun r a ↦ by simp only [map_smul, smul_neg, Prod.smul_mk, RingHom.id_apply] }
  adjoint_spec := fun xz w ↦ by
    change lp.xy.pairing xz.1 (lp.adjoint w) + lp.zw.pairing xz.2 (-w) =
      lp.zw.pairing (lp.A xz.1 - xz.2) w
    rw [lp.adjoint_spec, map_neg, map_sub, LinearMap.sub_apply]
    ring
  P := lp.P.prod lp.Q
  Q := ⊥
  b := lp.b
  c := (lp.c, 0)

theorem mem_toEqualityForm_eqPrimalFeasible_iff {xz : X × Z} :
    xz ∈ lp.toEqualityForm.eqPrimalFeasible ↔
      xz.1 ∈ lp.P ∧ xz.2 ∈ lp.Q ∧ lp.A xz.1 - xz.2 - lp.b = 0 :=
  and_assoc

theorem exists_eqPrimalFeasible_toEqualityForm_iff {x : X} :
    (∃ q : Z, (x, q) ∈ lp.toEqualityForm.eqPrimalFeasible) ↔ x ∈ lp.primalFeasible := by
  refine ⟨fun ⟨q, hmem, heq⟩ ↦ ⟨hmem.1, ?_⟩, fun ⟨hx, hAx⟩ ↦ ?_⟩
  · have hsub : lp.A x - lp.b = q := by
      have : lp.A x - q - lp.b = 0 := heq
      calc lp.A x - lp.b = (lp.A x - q - lp.b) + q := by abel
        _ = 0 + q := by rw [this]
        _ = q := zero_add q
    rw [hsub]
    exact hmem.2
  · refine ⟨lp.A x - lp.b, ⟨hx, hAx⟩, ?_⟩
    change lp.A x - (lp.A x - lp.b) - lp.b = 0
    abel

theorem mem_toEqualityForm_eqDualFeasible_iff {w : W} :
    w ∈ lp.toEqualityForm.eqDualFeasible ↔ w ∈ lp.dualFeasible := by
  change -lp.toEqualityForm.adjoint w + lp.toEqualityForm.c ∈ lp.toEqualityForm.dualConeP ↔
    w ∈ lp.dualFeasible
  rw [mem_dualConeP_iff, mem_dualFeasible_iff, mem_dualConeQ_iff, mem_dualConeP_iff]
  constructor
  · intro h
    refine ⟨fun q hq ↦ ?_, fun x hx ↦ ?_⟩
    · have := h (0, q) ⟨lp.P.zero_mem, hq⟩
      simpa [toEqualityForm, prodSeparatedDualPair] using this
    · have := h (x, 0) ⟨hx, lp.Q.zero_mem⟩
      simpa [toEqualityForm, prodSeparatedDualPair] using this
  · rintro ⟨hwQ, hwP⟩ ⟨x, q⟩ ⟨hx, hq⟩
    have hx' : 0 ≤ lp.xy.pairing x (-lp.adjoint w + lp.c) := hwP x hx
    have hq' : 0 ≤ lp.zw.pairing q w := hwQ q hq
    change 0 ≤ lp.xy.pairing x (-lp.adjoint w + lp.c) + lp.zw.pairing q (-(-w) + 0)
    rw [neg_neg, add_zero]
    exact add_nonneg hx' hq'

theorem toEqualityForm_primalVal_eq :
    sInf ((fun xz : X × Z ↦ (lp.toEqualityForm.xy.pairing xz lp.toEqualityForm.c : EReal)) ''
      lp.toEqualityForm.eqPrimalFeasible) = lp.primalVal := by
  rw [primalVal_def]
  congr 1
  ext r
  simp only [mem_image, Prod.exists]
  constructor
  · rintro ⟨x, q, hmem, hr⟩
    have hx : x ∈ lp.primalFeasible :=
      (lp.exists_eqPrimalFeasible_toEqualityForm_iff).mp ⟨q, hmem⟩
    refine ⟨x, hx, ?_⟩
    simpa [toEqualityForm, prodSeparatedDualPair] using hr
  · rintro ⟨x, hx, hr⟩
    obtain ⟨q, hq⟩ := (lp.exists_eqPrimalFeasible_toEqualityForm_iff).mpr hx
    refine ⟨x, q, hq, ?_⟩
    simpa [toEqualityForm, prodSeparatedDualPair] using hr

theorem toEqualityForm_dualVal_eq :
    sSup ((fun w : W ↦ (lp.toEqualityForm.zw.pairing lp.toEqualityForm.b w : EReal)) ''
      lp.toEqualityForm.eqDualFeasible) = lp.dualVal := by
  rw [dualVal_def]
  congr 1
  ext r
  simp only [mem_image, lp.mem_toEqualityForm_eqDualFeasible_iff]
  rfl

end Basic

end ConicLP

end Papers.arxiv_2601_10390
