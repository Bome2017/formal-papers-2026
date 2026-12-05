module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyang Lu, Yanyong Hong, "On $q$-pre-Lie
   algebras", arXiv:2607.08389v3, https://arxiv.org/abs/2607.08389. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_08389/README.md.
-/

public import PaperLib.Algebra.Lie.WittAlgebra.WittType
public import PaperLib.RingTheory.LaurentSeries.Virasoro
public import Papers.arxiv_2607_08389.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Lie.Submodule
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Lie.OfAssociative

/-!
# The Witt Algebra, Indecomposable Weight Modules, and Automorphisms (Section 3.1)

This module formalizes the Witt algebra setup (using `LieAlgebra.WittType (Int.castAddHom k)`),
weight-module and indecomposability notions, the three standard infinite-dimensional representation
families `V_α`, `V^β`, and `V_{α,β}`, and the classification of Lie algebra automorphisms of the
Witt algebra from Section 3.1 of Chengyang Lu and Yanyong Hong, "On $q$-pre-Lie algebras"
(`arXiv:2607.08389v3`), proved over standard Lean axioms.

## Main declarations

* `WittAlgebra`, `wittBasis`, `W`, `wittBracket_W`: the Witt Lie algebra over a commutative ring
  `k` with basis `{W_m | m ∈ ℤ}` and bracket `⁅W_m, W_n⁆ = (n - m) • W_{m + n}`.
* `toFormalWitt`, `toFormalWitt_W`, `toFormalWitt_injective`: injective Lie algebra embedding
  into `FormalWitt k` sending `W_m ↦ -FormalWitt.gen k m`.
* `wittWeightSpace`, `IsWittWeightRep`, `isWittWeightRep_iff_isInternal`,
  `IsIndecomposableLieModule`: weight space decomposition and indecomposability for
  representations of `WittAlgebra k`.
* `WittVAlpha`, `WittVBeta`, `WittVAlphaBeta` (with bases `vAlpha`, `vBeta`, `vAlphaBeta`):
  the three families of infinite-dimensional weight representations `V_α`, `V^β`, and
  `V_{α,β}` of `WittAlgebra k`, together with `IsWittWeightRep` proofs and complex shift
  normalization `0 ≤ α.re < 1`.
* `wittScaleLieEquiv`, `wittNegFlipLieEquiv`, `witt_lieEquiv_classification`: complete
  classification of `k`-Lie algebra automorphisms of `WittAlgebra k` over any characteristic-zero
  field `k`.

## Source correspondence

* `q-pre-Lie_algebras-11-13-Final-1.tex`: Section 3.1
  (lines 1052–1078), and the Witt Lie automorphism classification underlying Proposition
  `\ref{pro-isom-iff}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_08389

open LieAlgebra LieModule

section GradedAction

/-- Graded bilinear action on `ℤ →₀ k` induced by structure constants `c : ℤ → ℤ → k`:
`(f, g) ↦ ∑_{m, n} c m n * f(m) * g(n) • single (m + n) 1`. -/
def gradedAction {k : Type*} [CommRing k] (c : ℤ → ℤ → k) (f g : ℤ →₀ k) : ℤ →₀ k :=
  f.sum fun m a ↦ g.sum fun n b ↦ Finsupp.single (m + n) (c m n * (a * b))

/-- Definitional unfolding of `gradedAction`. -/
theorem gradedAction_def {k : Type*} [CommRing k] (c : ℤ → ℤ → k) (f g : ℤ →₀ k) :
    gradedAction c f g =
      f.sum fun m a ↦ g.sum fun n b ↦ Finsupp.single (m + n) (c m n * (a * b)) := by rfl

/-- Evaluation of `gradedAction` on single basis vectors. -/
@[simp] theorem gradedAction_single {k : Type*} [CommRing k] (c : ℤ → ℤ → k)
    (m n : ℤ) (a b : k) :
    gradedAction c (Finsupp.single m a) (Finsupp.single n b) =
      Finsupp.single (m + n) (c m n * (a * b)) := by
  simp only [gradedAction]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

private lemma gradedAction_zero_left {k : Type*} [CommRing k] (c : ℤ → ℤ → k) (g : ℤ →₀ k) :
    gradedAction c 0 g = 0 := Finsupp.sum_zero_index

private lemma gradedAction_zero_right {k : Type*} [CommRing k] (c : ℤ → ℤ → k) (f : ℤ →₀ k) :
    gradedAction c f 0 = 0 := by simp [gradedAction]

private lemma gradedAction_add_left {k : Type*} [CommRing k] (c : ℤ → ℤ → k)
    (f₁ f₂ g : ℤ →₀ k) :
    gradedAction c (f₁ + f₂) g = gradedAction c f₁ g + gradedAction c f₂ g := by
  refine Finsupp.sum_add_index' (fun m ↦ by simp) fun m a₁ a₂ ↦ ?_
  rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun n b ↦ by rw [add_mul, mul_add, Finsupp.single_add]

private lemma gradedAction_add_right {k : Type*} [CommRing k] (c : ℤ → ℤ → k)
    (f g₁ g₂ : ℤ →₀ k) :
    gradedAction c f (g₁ + g₂) = gradedAction c f g₁ + gradedAction c f g₂ := by
  simp only [gradedAction]; rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun m a ↦ ?_
  refine Finsupp.sum_add_index' (fun n ↦ by simp) fun n b₁ b₂ ↦ ?_
  rw [mul_add, mul_add, Finsupp.single_add]

private lemma gradedAction_smul_left {k : Type*} [CommRing k] (c : ℤ → ℤ → k) (r : k)
    (f g : ℤ →₀ k) :
    gradedAction c (r • f) g = r • gradedAction c f g := by
  simp only [gradedAction]
  rw [Finsupp.sum_smul_index' (fun m ↦ by simp), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun m a ↦ ?_
  rw [Finsupp.smul_sum]
  exact Finsupp.sum_congr fun n b ↦ by
    rw [smul_eq_mul, Finsupp.smul_single, smul_eq_mul]; congr 1; ring

private lemma gradedAction_smul_right {k : Type*} [CommRing k] (c : ℤ → ℤ → k) (r : k)
    (f g : ℤ →₀ k) :
    gradedAction c f (r • g) = r • gradedAction c f g := by
  simp only [gradedAction]; rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun m a ↦ ?_
  rw [Finsupp.sum_smul_index' (fun n ↦ by simp), Finsupp.smul_sum]
  exact Finsupp.sum_congr fun n b ↦ by
    rw [smul_eq_mul, Finsupp.smul_single, smul_eq_mul]; congr 1; ring

private lemma gradedAction_apply {k : Type*} [CommRing k] (c : ℤ → ℤ → k)
    (f g : ℤ →₀ k) (l : ℤ) :
    gradedAction c f g l = f.sum fun m a ↦ c m (l - m) * (a * g (l - m)) := by
  simp only [gradedAction, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun m a ↦ ?_
  rw [Finsupp.sum]
  by_cases hm : l - m ∈ g.support
  · rw [Finset.sum_eq_single (l - m) (fun n _ hne ↦ by
      rw [Finsupp.single_eq_of_ne (by omega)]) (fun h ↦ absurd hm h)]
    rw [show m + (l - m) = l by omega, Finsupp.single_eq_same]
  · rw [Finset.sum_eq_zero (fun n hn ↦ Finsupp.single_eq_of_ne (fun heq ↦ hm (by
      rwa [show l - m = n by omega])))]
    rw [Finsupp.notMem_support_iff.mp hm, mul_zero, mul_zero]

private lemma gradedAction_self_eq_zero {k : Type*} [CommRing k] (c : ℤ → ℤ → k)
    (hdiag : ∀ m, c m m = 0) (hskew : ∀ m n, c m n + c n m = 0) (f : ℤ →₀ k) :
    gradedAction c f f = 0 := by
  have hskew_act : ∀ u v : ℤ →₀ k, gradedAction c u v + gradedAction c v u = 0 := by
    intro u v
    induction u using Finsupp.induction_linear with
    | zero => simp [gradedAction_zero_left, gradedAction_zero_right]
    | add u₁ u₂ ih₁ ih₂ =>
      rw [gradedAction_add_left, gradedAction_add_right, add_add_add_comm, ih₁, ih₂, add_zero]
    | single m a =>
      induction v using Finsupp.induction_linear with
      | zero => simp [gradedAction_zero_left, gradedAction_zero_right]
      | add v₁ v₂ ih₁ ih₂ =>
        rw [gradedAction_add_right, gradedAction_add_left, add_add_add_comm, ih₁, ih₂, add_zero]
      | single n b =>
        rw [gradedAction_single, gradedAction_single, add_comm n m, mul_comm b a,
          ← Finsupp.single_add, ← add_mul, hskew m n, zero_mul, Finsupp.single_zero]
  induction f using Finsupp.induction_linear with
  | zero => exact gradedAction_zero_left c 0
  | add f₁ f₂ ih₁ ih₂ =>
    rw [gradedAction_add_left, gradedAction_add_right, gradedAction_add_right, ih₁, ih₂,
      zero_add, add_zero, hskew_act f₁ f₂]
  | single m a => rw [gradedAction_single, hdiag m, zero_mul, Finsupp.single_zero]

private lemma gradedAction_leibniz {k : Type*} [CommRing k] (c : ℤ → ℤ → k)
    (hc : ∀ m n i : ℤ,
      c n i * c m (n + i) - c m i * c n (m + i) = ((n - m : ℤ) : k) * c (m + n) i)
    (f g v : ℤ →₀ k) :
    gradedAction c f (gradedAction c g v) =
      gradedAction c (gradedAction (fun m n ↦ ((n - m : ℤ) : k)) f g) v +
        gradedAction c g (gradedAction c f v) := by
  apply eq_add_of_sub_eq; symm
  induction f using Finsupp.induction_linear with
  | zero => simp [gradedAction_zero_left, gradedAction_zero_right]
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [gradedAction_add_left, ih₁, ih₂, gradedAction_add_right]; abel
  | single m a =>
    induction g using Finsupp.induction_linear with
    | zero => simp [gradedAction_zero_left, gradedAction_zero_right]
    | add g₁ g₂ ih₁ ih₂ =>
      simp only [gradedAction_add_right, gradedAction_add_left, ih₁, ih₂]; abel
    | single n b =>
      induction v using Finsupp.induction_linear with
      | zero => simp [gradedAction_zero_right]
      | add v₁ v₂ ih₁ ih₂ => simp only [gradedAction_add_right, ih₁, ih₂]; abel
      | single i d =>
        simp only [gradedAction_single]
        rw [add_assoc m n i, show n + (m + i) = m + (n + i) by omega, ← Finsupp.single_sub]
        congr 1; linear_combination (a * b * d) * (hc m n i).symm

end GradedAction

section WittAlgebraDef

/-- The Witt Lie algebra `𝒲` over a commutative ring `k`, reusing
`LieAlgebra.WittType (Int.castAddHom k)` from `PaperLib.Algebra.Lie.WittAlgebra.WittType`
with generators `W_m = LieAlgebra.WittType.e m` satisfying
`⁅W_m, W_n⁆ = (n - m) • W_{m + n}`. -/
public abbrev WittAlgebra (k : Type*) [CommRing k] :=
  LieAlgebra.WittType (Int.castAddHom k)

/-- The `m`-th Witt basis generator `W_m` (`m ∈ ℤ`) in `WittAlgebra k`. -/
def W {k : Type*} [CommRing k] (m : ℤ) : WittAlgebra k :=
  LieAlgebra.WittType.e m

/-- Definitional unfolding of `W`. -/
theorem W_def {k : Type*} [CommRing k] (m : ℤ) :
    (W m : WittAlgebra k) = LieAlgebra.WittType.e m := by rfl

/-- Basis `{W_m | m ∈ ℤ}` of `WittAlgebra k` over any commutative ring `k`. -/
def wittBasis (k : Type*) [CommRing k] : Module.Basis ℤ k (WittAlgebra k) :=
  LieAlgebra.WittType.basis

/-- Evaluating `wittBasis k` at `m` yields `W m`. -/
@[simp] theorem wittBasis_apply {k : Type*} [CommRing k] (m : ℤ) :
    wittBasis k m = W m :=
  LieAlgebra.WittType.basis_apply m

/-- Coordinate representation of `W m` in `wittBasis k`. -/
@[simp] theorem wittBasis_repr_W {k : Type*} [CommRing k] (m : ℤ) :
    (wittBasis k).repr (W m : WittAlgebra k) = Finsupp.single m 1 := by
  rw [← wittBasis_apply, Module.Basis.repr_self]

/-- Expansion of any element `x : WittAlgebra k` in the basis `{W_m | m ∈ ℤ}`. -/
theorem witt_eq_sum_W {k : Type*} [CommRing k] (x : WittAlgebra k) :
    x = ((wittBasis k).repr x).sum fun m a ↦ a • W m := by
  simpa only [Finsupp.linearCombination_apply, wittBasis_apply] using
    ((wittBasis k).linearCombination_repr x).symm

/-- Every Witt generator `W m` is nonzero over a nontrivial ring. -/
theorem W_ne_zero {k : Type*} [CommRing k] [Nontrivial k] (m : ℤ) :
    (W m : WittAlgebra k) ≠ 0 :=
  LieAlgebra.WittType.e_ne_zero m

/-- Fundamental Witt Lie bracket relation: `⁅W_m, W_n⁆ = (n - m) • W_{m + n}`. -/
@[simp] theorem wittBracket_W {k : Type*} [CommRing k] (m n : ℤ) :
    ⁅(W m : WittAlgebra k), (W n : WittAlgebra k)⁆ = ((n - m : ℤ) : k) • W (m + n) := by
  rw [W_def, W_def, W_def, LieAlgebra.WittType.lie_e_e]
  congr 1
  exact (Int.cast_sub n m).symm

private lemma witt_linearMap_ext {k M : Type*} [CommRing k] [AddCommMonoid M] [Module k M]
    {F G : WittAlgebra k →ₗ[k] M} (h : ∀ m : ℤ, F (W m) = G (W m)) : F = G :=
  (wittBasis k).ext fun m ↦ by simpa only [wittBasis_apply] using h m

/-- Coordinate representation of the Witt Lie bracket in `wittBasis k`. -/
theorem wittBasis_repr_lie {k : Type*} [CommRing k] (x y : WittAlgebra k) :
    (wittBasis k).repr ⁅x, y⁆ =
      gradedAction (fun m n ↦ ((n - m : ℤ) : k))
        ((wittBasis k).repr x) ((wittBasis k).repr y) := by
  have hx : ∀ m : ℤ, (wittBasis k).repr ⁅(W m : WittAlgebra k), y⁆ =
      gradedAction (fun m n ↦ ((n - m : ℤ) : k))
        ((wittBasis k).repr (W m : WittAlgebra k)) ((wittBasis k).repr y) := fun m ↦ by
    let L₁ : WittAlgebra k →ₗ[k] (ℤ →₀ k) :=
      (wittBasis k).repr.toLinearMap.comp (LieAlgebra.lieBracket k (WittAlgebra k) (W m))
    let L₂ : WittAlgebra k →ₗ[k] (ℤ →₀ k) :=
      { toFun := fun z ↦ gradedAction (fun a b ↦ ((b - a : ℤ) : k))
          ((wittBasis k).repr (W m : WittAlgebra k)) ((wittBasis k).repr z)
        map_add' := fun z₁ z₂ ↦ by rw [map_add, gradedAction_add_right]
        map_smul' := fun r z ↦ by
          rw [RingHom.id_apply, map_smul, gradedAction_smul_right] }
    refine LinearMap.congr_fun (witt_linearMap_ext (F := L₁) (G := L₂) fun n ↦ ?_) y
    change (wittBasis k).repr ⁅(W m : WittAlgebra k), (W n : WittAlgebra k)⁆ =
      gradedAction (fun a b ↦ ((b - a : ℤ) : k))
        ((wittBasis k).repr (W m : WittAlgebra k))
        ((wittBasis k).repr (W n : WittAlgebra k))
    have hWm : (wittBasis k).repr (W m) = Finsupp.single m (1 : k) := wittBasis_repr_W m
    have hWn : (wittBasis k).repr (W n) = Finsupp.single n (1 : k) := wittBasis_repr_W n
    rw [wittBracket_W, map_smul, wittBasis_repr_W, hWm, hWn, gradedAction_single,
      Finsupp.smul_single, smul_eq_mul, mul_one, mul_one, mul_one]
  let R₁ : WittAlgebra k →ₗ[k] (ℤ →₀ k) :=
    (wittBasis k).repr.toLinearMap.comp ((LieAlgebra.lieBracket k (WittAlgebra k)).flip y)
  let R₂ : WittAlgebra k →ₗ[k] (ℤ →₀ k) :=
    { toFun := fun z ↦ gradedAction (fun a b ↦ ((b - a : ℤ) : k))
        ((wittBasis k).repr z) ((wittBasis k).repr y)
      map_add' := fun z₁ z₂ ↦ by rw [map_add, gradedAction_add_left]
      map_smul' := fun r z ↦ by
        rw [RingHom.id_apply, map_smul, gradedAction_smul_left] }
  exact LinearMap.congr_fun (witt_linearMap_ext (F := R₁) (G := R₂) hx) x

/-- Coordinate action of `ad (W 0)` in `wittBasis k`. -/
@[simp] theorem lie_W_zero_repr {k : Type*} [CommRing k] (y : WittAlgebra k) (j : ℤ) :
    (wittBasis k).repr ⁅(W 0 : WittAlgebra k), y⁆ j = (j : k) * (wittBasis k).repr y j := by
  let L₁ : WittAlgebra k →ₗ[k] k :=
    { toFun := fun z ↦ (wittBasis k).repr ⁅(W 0 : WittAlgebra k), z⁆ j
      map_add' := fun z₁ z₂ ↦ by rw [lie_add, map_add, Finsupp.add_apply]
      map_smul' := fun r z ↦ by
        rw [RingHom.id_apply, lie_smul, map_smul, Finsupp.smul_apply, smul_eq_mul] }
  let L₂ : WittAlgebra k →ₗ[k] k :=
    { toFun := fun z ↦ (j : k) * (wittBasis k).repr z j
      map_add' := fun z₁ z₂ ↦ by rw [map_add, Finsupp.add_apply, mul_add]
      map_smul' := fun r z ↦ by
        rw [RingHom.id_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]; ring }
  refine LinearMap.congr_fun (witt_linearMap_ext (F := L₁) (G := L₂) fun m ↦ ?_) y
  change (wittBasis k).repr ⁅(W 0 : WittAlgebra k), (W m : WittAlgebra k)⁆ j =
    (j : k) * (wittBasis k).repr (W m : WittAlgebra k) j
  rw [wittBracket_W, zero_add, sub_zero, map_smul, wittBasis_repr_W, Finsupp.smul_single,
    smul_eq_mul, mul_one]
  by_cases h : j = m
  · subst h; simp
  · simp [h]

private lemma witt_map_lie_of_W {k M : Type*} [CommRing k] [LieRing M] [LieAlgebra k M]
    (F : WittAlgebra k →ₗ[k] M)
    (hW : ∀ m n : ℤ, F ⁅(W m : WittAlgebra k), (W n : WittAlgebra k)⁆ = ⁅F (W m), F (W n)⁆)
    (x y : WittAlgebra k) : F ⁅x, y⁆ = ⁅F x, F y⁆ := by
  have hx : ∀ m : ℤ, F ⁅(W m : WittAlgebra k), y⁆ = ⁅F (W m), F y⁆ := fun m ↦ by
    let L₁ : WittAlgebra k →ₗ[k] M := F.comp (LieAlgebra.lieBracket k (WittAlgebra k) (W m))
    let L₂ : WittAlgebra k →ₗ[k] M :=
      { toFun := fun z ↦ ⁅F (W m), F z⁆
        map_add' := fun z₁ z₂ ↦ by rw [map_add, lie_add]
        map_smul' := fun r z ↦ by rw [RingHom.id_apply, map_smul, lie_smul] }
    exact LinearMap.congr_fun (witt_linearMap_ext (F := L₁) (G := L₂) (hW m)) y
  let R₁ : WittAlgebra k →ₗ[k] M := F.comp ((LieAlgebra.lieBracket k (WittAlgebra k)).flip y)
  let R₂ : WittAlgebra k →ₗ[k] M :=
    { toFun := fun z ↦ ⁅F z, F y⁆
      map_add' := fun z₁ z₂ ↦ by rw [map_add, add_lie]
      map_smul' := fun r z ↦ by rw [RingHom.id_apply, map_smul, smul_lie] }
  exact LinearMap.congr_fun (witt_linearMap_ext (F := R₁) (G := R₂) hx) x

section FormalWittBridge

variable {k : Type*} [CommRing k]

private def toFormalWittLinear : WittAlgebra k →ₗ[k] FormalWitt k :=
  (wittBasis k).constr k fun m ↦ -FormalWitt.gen k m

/-- Canonical `k`-Lie algebra homomorphism embedding `WittAlgebra k` into `FormalWitt k` via
`W_m ↦ -FormalWitt.gen k m`. -/
def toFormalWitt : WittAlgebra k →ₗ⁅k⁆ FormalWitt k :=
  { toFormalWittLinear with
    map_lie' := by
      intro x y
      refine witt_map_lie_of_W toFormalWittLinear (fun m n ↦ ?_) x y
      have hFW : ∀ i : ℤ, toFormalWittLinear (W i : WittAlgebra k) = -FormalWitt.gen k i :=
        fun i ↦ by rw [toFormalWittLinear, ← wittBasis_apply, Module.Basis.constr_basis]
      rw [wittBracket_W, map_smul, hFW, hFW, hFW, lie_neg, neg_lie, neg_neg, FormalWitt.lie_gen,
        Int.cast_smul_eq_zsmul, smul_neg, ← neg_zsmul]
      congr 1; ring }

/-- `toFormalWitt` maps `W m` to `-FormalWitt.gen k m`. -/
@[simp] theorem toFormalWitt_W (m : ℤ) :
    toFormalWitt (W m : WittAlgebra k) = -FormalWitt.gen k m := by
  change toFormalWittLinear (W m) = _
  rw [toFormalWittLinear, ← wittBasis_apply, Module.Basis.constr_basis]

/-- `toFormalWitt` is injective over any commutative ring `k`. -/
theorem toFormalWitt_injective : Function.Injective (toFormalWitt (k := k)) := by
  intro x y hxy
  apply (wittBasis k).repr.injective; ext m
  have hcoeff := congrArg (fun z : FormalWitt k ↦ z.toLaurent.coeff (m + 1)) hxy
  let toL : FormalWitt k →+ LaurentSeries k :=
    { toFun := FormalWitt.toLaurent
      map_zero' := FormalWitt.toLaurent_zero
      map_add' := FormalWitt.toLaurent_add }
  have hsum : ∀ u : WittAlgebra k,
      (toFormalWitt u).toLaurent.coeff (m + 1) = (wittBasis k).repr u m := fun u ↦ by
    have hu : toFormalWitt u =
        ((wittBasis k).repr u).sum fun i a ↦ a • (-FormalWitt.gen k i) := by
      conv_lhs => rw [witt_eq_sum_W u]
      rw [map_finsuppSum]
      exact Finsupp.sum_congr fun i _ ↦ by rw [map_smul, toFormalWitt_W]
    let coeffL : LaurentSeries k →+ k :=
      { toFun := fun f ↦ f.coeff (m + 1), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    change coeffL (toL (toFormalWitt u)) = _
    rw [hu, Finsupp.sum, map_sum toL, map_sum coeffL]
    by_cases hm : m ∈ ((wittBasis k).repr u).support
    · rw [Finset.sum_eq_single m
        (fun i _ hne ↦ by
          change (FormalWitt.toLaurent
            (((wittBasis k).repr u i) • (-FormalWitt.gen k i))).coeff (m + 1) = 0
          simp [FormalWitt.toLaurent_smul, FormalWitt.toLaurent_neg, FormalWitt.toLaurent_gen,
            HahnSeries.coeff_single_of_ne (by omega : m + 1 ≠ i + 1)])
        (fun h ↦ absurd hm h)]
      change (FormalWitt.toLaurent
        (((wittBasis k).repr u m) • (-FormalWitt.gen k m))).coeff (m + 1) = _
      simp [FormalWitt.toLaurent_smul, FormalWitt.toLaurent_neg, FormalWitt.toLaurent_gen]
    · rw [Finset.sum_eq_zero fun i hi ↦ by
        have hne : m + 1 ≠ i + 1 := fun heq ↦ hm (by rwa [show m = i by omega])
        change (FormalWitt.toLaurent
          (((wittBasis k).repr u i) • (-FormalWitt.gen k i))).coeff (m + 1) = 0
        simp [FormalWitt.toLaurent_smul, FormalWitt.toLaurent_neg, FormalWitt.toLaurent_gen,
          HahnSeries.coeff_single_of_ne hne]]
      rw [Finsupp.notMem_support_iff.mp hm]
  rwa [hsum x, hsum y] at hcoeff

end FormalWittBridge

end WittAlgebraDef

section WeightAndIndecomposability

/-- The `μ`-weight space `{v ∈ V | ⁅W 0, v⁆ = μ • v}` of a representation `V` of `WittAlgebra k`. -/
def wittWeightSpace (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    [LieRingModule (WittAlgebra k) V] [LieModule k (WittAlgebra k) V] (μ : k) :
    Submodule k V :=
  Module.End.eigenspace (LieModule.toEnd k (WittAlgebra k) V (W 0)) μ

/-- Definitional unfolding of `wittWeightSpace`. -/
theorem wittWeightSpace_def (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    [LieRingModule (WittAlgebra k) V] [LieModule k (WittAlgebra k) V] (μ : k) :
    wittWeightSpace k V μ =
      Module.End.eigenspace (LieModule.toEnd k (WittAlgebra k) V (W 0)) μ := by rfl

/-- Membership characterization for `wittWeightSpace`. -/
@[simp] theorem mem_wittWeightSpace_iff {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [LieRingModule (WittAlgebra k) V] [LieModule k (WittAlgebra k) V] {μ : k} {v : V} :
    v ∈ wittWeightSpace k V μ ↔ ⁅(W 0 : WittAlgebra k), v⁆ = μ • v :=
  Module.End.mem_eigenspace_iff

/-- A representation `V` of `WittAlgebra k` is a weight representation if it is spanned by its
`W 0`-weight spaces. -/
def IsWittWeightRep (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    [LieRingModule (WittAlgebra k) V] [LieModule k (WittAlgebra k) V] : Prop :=
  ⨆ μ : k, wittWeightSpace k V μ = ⊤

/-- Definitional unfolding of `IsWittWeightRep`. -/
theorem isWittWeightRep_def (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    [LieRingModule (WittAlgebra k) V] [LieModule k (WittAlgebra k) V] :
    IsWittWeightRep k V ↔ ⨆ μ : k, wittWeightSpace k V μ = ⊤ := Iff.rfl

/-- Characterization of `IsWittWeightRep`. -/
@[simp] theorem isWittWeightRep_iff (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    [LieRingModule (WittAlgebra k) V] [LieModule k (WittAlgebra k) V] :
    IsWittWeightRep k V ↔ ⨆ μ : k, wittWeightSpace k V μ = ⊤ := Iff.rfl

/-- Over any field `k`, a representation `V` of `WittAlgebra k` satisfies `IsWittWeightRep` if
and only if `V` decomposes internally as the direct sum `⨁ μ : k, wittWeightSpace k V μ`. -/
theorem isWittWeightRep_iff_isInternal {k : Type*} (V : Type*) [Field k] [DecidableEq k]
    [AddCommGroup V] [Module k V] [LieRingModule (WittAlgebra k) V]
    [LieModule k (WittAlgebra k) V] :
    IsWittWeightRep k V ↔ DirectSum.IsInternal (wittWeightSpace k V) := by
  rw [isWittWeightRep_iff, DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  exact ⟨fun h ↦ ⟨Module.End.eigenspaces_iSupIndep _, h⟩, fun h ↦ h.2⟩

/-- A representation `V` of a Lie algebra `L` is indecomposable if it cannot be written as a
direct sum of two proper nontrivial `LieSubmodule`s. -/
def IsIndecomposableLieModule (k L V : Type*) [CommRing k] [LieRing L]
    [AddCommGroup V] [Module k V] [LieRingModule L V] : Prop :=
  ∀ S₁ S₂ : LieSubmodule k L V, S₁ ⊔ S₂ = ⊤ → S₁ ⊓ S₂ = ⊥ → S₁ = ⊥ ∨ S₂ = ⊥

/-- Definitional unfolding of `IsIndecomposableLieModule`. -/
theorem isIndecomposableLieModule_def (k L V : Type*) [CommRing k] [LieRing L]
    [AddCommGroup V] [Module k V] [LieRingModule L V] :
    IsIndecomposableLieModule k L V ↔
      ∀ S₁ S₂ : LieSubmodule k L V, S₁ ⊔ S₂ = ⊤ → S₁ ⊓ S₂ = ⊥ → S₁ = ⊥ ∨ S₂ = ⊥ := Iff.rfl

/-- Characterization of `IsIndecomposableLieModule`. -/
@[simp] theorem isIndecomposableLieModule_iff (k L V : Type*) [CommRing k] [LieRing L]
    [AddCommGroup V] [Module k V] [LieRingModule L V] :
    IsIndecomposableLieModule k L V ↔
      ∀ S₁ S₂ : LieSubmodule k L V, S₁ ⊔ S₂ = ⊤ → S₁ ⊓ S₂ = ⊥ → S₁ = ⊥ ∨ S₂ = ⊥ := Iff.rfl

/-- Equivalent formulation of indecomposability: no pair of proper complementary `LieSubmodule`s
exists. -/
theorem isIndecomposableLieModule_iff_not_exists_isCompl (k L V : Type*) [CommRing k] [LieRing L]
    [AddCommGroup V] [Module k V] [LieRingModule L V] :
    IsIndecomposableLieModule k L V ↔
      ¬ ∃ S₁ S₂ : LieSubmodule k L V, S₁ ≠ ⊤ ∧ S₂ ≠ ⊤ ∧ IsCompl S₁ S₂ := by
  rw [isIndecomposableLieModule_iff]
  constructor
  · rintro h ⟨S₁, S₂, h1t, h2t, hcomp⟩
    rcases h S₁ S₂ hcomp.sup_eq_top hcomp.inf_eq_bot with rfl | rfl
    · exact h2t (by simpa using hcomp.sup_eq_top)
    · exact h1t (by simpa using hcomp.sup_eq_top)
  · intro h S₁ S₂ hsup hinf
    by_contra! hne; apply h
    refine ⟨S₁, S₂, fun ht ↦ hne.2 ?_, fun ht ↦ hne.1 ?_,
      ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩⟩ <;> simpa [ht] using hinf

end WeightAndIndecomposability

section RepresentationFamilies

section VAlpha

/-- Representation `V_α` of `WittAlgebra k` on `ℤ →₀ k`, with `W_m v_i = (m + i) v_{m + i}` for
`i ≠ 0` and `W_m v_0 = m (α + m) v_m`. -/
@[ext]
structure WittVAlpha (k : Type*) [Zero k] (α : k) where
  /-- Coordinate representation of a vector in `V_α` in `ℤ →₀ k`. -/
  toFinsupp : ℤ →₀ k

namespace WittVAlpha

section Zero
variable {k : Type*} [Zero k] {α : k}
/-- Equivalence between `ℤ →₀ k` and `WittVAlpha k α`. -/
def ofFinsupp : (ℤ →₀ k) ≃ WittVAlpha k α := ⟨mk, toFinsupp, fun _ ↦ by rfl, fun _ ↦ by rfl⟩
instance instZero : Zero (WittVAlpha k α) := ofFinsupp.symm.zero
instance instInhabited : Inhabited (WittVAlpha k α) := ⟨0⟩
instance instSubsingleton [Subsingleton k] : Subsingleton (WittVAlpha k α) :=
  ofFinsupp.symm.injective.subsingleton
/-- Underlying `Finsupp` of `0 : WittVAlpha k α`. -/
@[simp] theorem toFinsupp_zero : (0 : WittVAlpha k α).toFinsupp = 0 := by rfl
end Zero

section AddCommGroup
variable {k : Type*} [AddCommGroup k] {α : k}
instance instAddCommGroup : AddCommGroup (WittVAlpha k α) := ofFinsupp.symm.addCommGroup
instance instNontrivial [Nontrivial k] : Nontrivial (WittVAlpha k α) :=
  (ofFinsupp (k := k) (α := α)).injective.nontrivial
/-- Underlying `Finsupp` of `u + v` in `WittVAlpha k α`. -/
@[simp] theorem toFinsupp_add (u v : WittVAlpha k α) :
    (u + v).toFinsupp = u.toFinsupp + v.toFinsupp := by rfl
/-- Underlying `Finsupp` of `-v` in `WittVAlpha k α`. -/
@[simp] theorem toFinsupp_neg (v : WittVAlpha k α) : (-v).toFinsupp = -v.toFinsupp := by rfl
/-- Underlying `Finsupp` of `u - v` in `WittVAlpha k α`. -/
@[simp] theorem toFinsupp_sub (u v : WittVAlpha k α) :
    (u - v).toFinsupp = u.toFinsupp - v.toFinsupp := by rfl
end AddCommGroup

section Module
variable {k : Type*} [Ring k] {α : k}
instance instModule : Module k (WittVAlpha k α) :=
  ({ toFun := toFinsupp, invFun := ofFinsupp, left_inv := fun _ ↦ by rfl,
     right_inv := fun _ ↦ by rfl, map_add' := fun _ _ ↦ by rfl } :
      WittVAlpha k α ≃+ (ℤ →₀ k)).module k
/-- Underlying `Finsupp` of `r • v` in `WittVAlpha k α`. -/
@[simp] theorem toFinsupp_smul (r : k) (v : WittVAlpha k α) :
    (r • v).toFinsupp = r • v.toFinsupp := by rfl
variable (k α) in
/-- `k`-linear equivalence `WittVAlpha k α ≃ₗ[k] (ℤ →₀ k)`. -/
def toFinsuppEquiv : WittVAlpha k α ≃ₗ[k] (ℤ →₀ k) :=
  { toFun := toFinsupp, invFun := ofFinsupp, left_inv := fun _ ↦ by rfl,
    right_inv := fun _ ↦ by rfl, map_add' := fun _ _ ↦ by rfl,
    map_smul' := fun _ _ ↦ by rfl }
/-- Evaluating `WittVAlpha.toFinsuppEquiv` extracts `toFinsupp`. -/
@[simp] theorem toFinsuppEquiv_apply (v : WittVAlpha k α) :
    toFinsuppEquiv k α v = v.toFinsupp := by rfl
end Module

end WittVAlpha

private def vAlphaCoeff {k : Type*} [CommRing k] (α : k) (m i : ℤ) : k :=
  if i = 0 then (m : k) * (α + (m : k)) else ((m + i : ℤ) : k)

private lemma vAlphaCoeff_lie {k : Type*} [CommRing k] (α : k) (m n i : ℤ) :
    vAlphaCoeff α n i * vAlphaCoeff α m (n + i) -
      vAlphaCoeff α m i * vAlphaCoeff α n (m + i) =
      ((n - m : ℤ) : k) * vAlphaCoeff α (m + n) i := by
  by_cases hi : i = 0
  · subst hi; simp only [vAlphaCoeff, add_zero, ↓reduceIte]
    by_cases hn : n = 0 <;> by_cases hm : m = 0 <;> simp [hm, hn] <;> ring
  · have hni : ∀ a b : ℤ, ((a + i : ℤ) : k) * vAlphaCoeff α b (a + i) =
        ((a + i : ℤ) : k) * ((b + a + i : ℤ) : k) := fun a b ↦ by
      by_cases h : a + i = 0
      · simp [vAlphaCoeff, h]
      · simp only [vAlphaCoeff, h, ↓reduceIte]; push_cast; ring
    have h1 : vAlphaCoeff α n i = ((n + i : ℤ) : k) := by simp [vAlphaCoeff, hi]
    have h2 : vAlphaCoeff α m i = ((m + i : ℤ) : k) := by simp [vAlphaCoeff, hi]
    have h3 : vAlphaCoeff α (m + n) i = ((m + n + i : ℤ) : k) := by
      simp [vAlphaCoeff, hi, add_assoc]
    rw [h1, h2, h3, hni n m, hni m n]; push_cast; ring

instance instBracketWittVAlpha {k : Type*} [CommRing k] {α : k} :
    Bracket (WittAlgebra k) (WittVAlpha k α) :=
  ⟨fun x v ↦ ⟨gradedAction
    (fun m i ↦ if i = 0 then (m : k) * (α + (m : k)) else ((m + i : ℤ) : k))
    ((wittBasis k).repr x) v.toFinsupp⟩⟩

private lemma gradedAction_witt_add_left {k : Type*} [CommRing k]
    (c : ℤ → ℤ → k) (x y : WittAlgebra k) (v : ℤ →₀ k) :
    gradedAction c ((wittBasis k).repr (x + y)) v =
      gradedAction c ((wittBasis k).repr x) v + gradedAction c ((wittBasis k).repr y) v := by
  rw [(wittBasis k).repr.map_add, gradedAction_add_left]

private lemma gradedAction_witt_smul_left {k : Type*} [CommRing k]
    (c : ℤ → ℤ → k) (r : k) (x : WittAlgebra k) (v : ℤ →₀ k) :
    gradedAction c ((wittBasis k).repr (r • x)) v =
      r • gradedAction c ((wittBasis k).repr x) v := by
  rw [(wittBasis k).repr.map_smul, gradedAction_smul_left]

private lemma gradedAction_witt_leibniz {k : Type*} [CommRing k]
    (c : ℤ → ℤ → k) (hc : ∀ m n i : ℤ, c n i * c m (n + i) - c m i * c n (m + i) =
      ((n - m : ℤ) : k) * c (m + n) i) (x y : WittAlgebra k) (v : ℤ →₀ k) :
    gradedAction c ((wittBasis k).repr x) (gradedAction c ((wittBasis k).repr y) v) =
      gradedAction c ((wittBasis k).repr ⁅x, y⁆) v +
        gradedAction c ((wittBasis k).repr y) (gradedAction c ((wittBasis k).repr x) v) := by
  rw [wittBasis_repr_lie]
  exact gradedAction_leibniz c hc ((wittBasis k).repr x) ((wittBasis k).repr y) v

instance instLieRingModuleWittVAlpha {k : Type*} [CommRing k] {α : k} :
    LieRingModule (WittAlgebra k) (WittVAlpha k α) where
  add_lie _ _ _ := by exact WittVAlpha.ext (gradedAction_witt_add_left (vAlphaCoeff α) _ _ _)
  lie_add _ _ _ := by exact WittVAlpha.ext (gradedAction_add_right (vAlphaCoeff α) _ _ _)
  leibniz_lie _ _ _ := by
    exact WittVAlpha.ext (gradedAction_witt_leibniz (vAlphaCoeff α) (vAlphaCoeff_lie α) _ _ _)

instance instLieModuleWittVAlpha {k : Type*} [CommRing k] {α : k} :
    LieModule k (WittAlgebra k) (WittVAlpha k α) where
  smul_lie _ _ _ := by exact WittVAlpha.ext (gradedAction_witt_smul_left (vAlphaCoeff α) _ _ _)
  lie_smul _ _ _ := by exact WittVAlpha.ext (gradedAction_smul_right (vAlphaCoeff α) _ _ _)

/-- Basis `{v_i | i ∈ ℤ}` of `WittVAlpha k α`. -/
def vAlphaBasis (k : Type*) [Ring k] (α : k) : Module.Basis ℤ k (WittVAlpha k α) :=
  Module.Basis.ofRepr (WittVAlpha.toFinsuppEquiv k α)

/-- Standard basis vector `v_i` in `WittVAlpha k α`. -/
def vAlpha {k : Type*} [Zero k] [One k] {α : k} (i : ℤ) : WittVAlpha k α := ⟨Finsupp.single i 1⟩

/-- Definitional unfolding of `vAlpha`. -/
theorem vAlpha_def {k : Type*} [Zero k] [One k] {α : k} (i : ℤ) :
    (vAlpha i : WittVAlpha k α) = ⟨Finsupp.single i 1⟩ := by rfl

/-- Underlying `Finsupp` of `vAlpha i`. -/
@[simp] theorem toFinsupp_vAlpha {k : Type*} [Zero k] [One k] {α : k} (i : ℤ) :
    (vAlpha i : WittVAlpha k α).toFinsupp = Finsupp.single i 1 := by rfl

/-- Evaluating `vAlphaBasis k α` at `i` yields `vAlpha i`. -/
@[simp] theorem vAlphaBasis_apply {k : Type*} [Ring k] (α : k) (i : ℤ) :
    vAlphaBasis k α i = vAlpha i := by rw [vAlphaBasis, Module.Basis.coe_ofRepr]; rfl

/-- Expansion of `v : WittVAlpha k α` in the basis `{vAlpha i | i ∈ ℤ}`. -/
theorem vAlpha_eq_sum {k : Type*} [CommRing k] {α : k} (v : WittVAlpha k α) :
    v = v.toFinsupp.sum fun i a ↦ a • vAlpha i := by
  apply WittVAlpha.ext
  have hv : (v.toFinsupp.sum fun i a ↦ a • (vAlpha i : WittVAlpha k α)).toFinsupp =
      v.toFinsupp.sum fun i a ↦ Finsupp.single i a := by
    rw [← WittVAlpha.toFinsuppEquiv_apply (k := k) (α := α), map_finsuppSum]
    exact Finsupp.sum_congr fun i a ↦ by
      rw [WittVAlpha.toFinsuppEquiv_apply, WittVAlpha.toFinsupp_smul, toFinsupp_vAlpha,
        Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hv, Finsupp.sum_single]

/-- Every basis vector `vAlpha i` is nonzero over a nontrivial ring. -/
theorem vAlpha_ne_zero {k : Type*} [Zero k] [One k] [NeZero (1 : k)] {α : k} (i : ℤ) :
    (vAlpha i : WittVAlpha k α) ≠ 0 := fun h ↦ (one_ne_zero : (1 : k) ≠ 0) <| by
  simpa using congrArg (fun v : WittVAlpha k α ↦ v.toFinsupp i) h

/-- Action of `W m` on `vAlpha i` in `WittVAlpha k α`. -/
@[simp] theorem lie_vAlpha {k : Type*} [CommRing k] {α : k} (m i : ℤ) :
    ⁅(W m : WittAlgebra k), (vAlpha i : WittVAlpha k α)⁆ =
      if i = 0 then ((m : k) * (α + (m : k))) • vAlpha m
      else ((m + i : ℤ) : k) • vAlpha (m + i) := by
  apply WittVAlpha.ext
  have hact : ⁅(W m : WittAlgebra k), (vAlpha i : WittVAlpha k α)⁆.toFinsupp =
      gradedAction (vAlphaCoeff α) ((wittBasis k).repr (W m : WittAlgebra k))
        (vAlpha i : WittVAlpha k α).toFinsupp := by rfl
  rw [hact, wittBasis_repr_W, toFinsupp_vAlpha, gradedAction_single, mul_one, mul_one]
  by_cases hi : i = 0
  · subst hi; simp [vAlphaCoeff]
  · simp [vAlphaCoeff, hi]

/-- Action of `W m` on `vAlpha i` for `i ≠ 0`. -/
theorem lie_vAlpha_of_ne_zero {k : Type*} [CommRing k] {α : k} (m : ℤ) {i : ℤ} (hi : i ≠ 0) :
    ⁅(W m : WittAlgebra k), (vAlpha i : WittVAlpha k α)⁆ =
      ((m + i : ℤ) : k) • vAlpha (m + i) := by
  rw [lie_vAlpha, ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]

/-- Action of `W m` on `vAlpha 0`. -/
theorem lie_vAlpha_zero {k : Type*} [CommRing k] {α : k} (m : ℤ) :
    ⁅(W m : WittAlgebra k), (vAlpha 0 : WittVAlpha k α)⁆ =
      ((m : k) * (α + (m : k))) • vAlpha m := by
  rw [lie_vAlpha, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- `W 0` acts on `vAlpha i` with weight `i`. -/
theorem lie_W_zero_vAlpha {k : Type*} [CommRing k] {α : k} (i : ℤ) :
    ⁅(W 0 : WittAlgebra k), (vAlpha i : WittVAlpha k α)⁆ = (i : k) • vAlpha i := by
  rw [lie_vAlpha]; split_ifs with hi
  · subst hi; simp
  · simp

/-- Coordinate formula for `⁅W 0, v⁆` in `WittVAlpha k α`. -/
@[simp] theorem lie_W_zero_vAlpha_toFinsupp {k : Type*} [CommRing k] {α : k}
    (v : WittVAlpha k α) (i : ℤ) :
    ⁅(W 0 : WittAlgebra k), v⁆.toFinsupp i = (i : k) * v.toFinsupp i := by
  have hact : ⁅(W 0 : WittAlgebra k), v⁆.toFinsupp i =
      gradedAction (vAlphaCoeff α) ((wittBasis k).repr (W 0 : WittAlgebra k))
        v.toFinsupp i := by rfl
  rw [hact, gradedAction_apply, wittBasis_repr_W, Finsupp.sum_single_index (by simp), one_mul,
    sub_zero]
  by_cases hi : i = 0
  · subst hi; simp [vAlphaCoeff]
  · simp [vAlphaCoeff, hi]

/-- `WittVAlpha k α` is a weight representation of `WittAlgebra k`. -/
theorem isWittWeightRep_vAlpha {k : Type*} [CommRing k] (α : k) :
    IsWittWeightRep k (WittVAlpha k α) := by
  rw [isWittWeightRep_iff, eq_top_iff]; intro v _; rw [vAlpha_eq_sum v]
  exact Submodule.finsuppSum_mem _ _ _ _ fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.mem_iSup_of_mem (i : k) (mem_wittWeightSpace_iff.mpr (lie_W_zero_vAlpha i)))

end VAlpha

section VBeta

/-- Representation `V^β` of `WittAlgebra k` on `ℤ →₀ k`, with `W_m v_i = i v_{m + i}` for
`m + i ≠ 0` and `W_i v_{-i} = -i (β + i) v_0`. -/
@[ext]
structure WittVBeta (k : Type*) [Zero k] (β : k) where
  /-- Coordinate representation of a vector in `V^β` in `ℤ →₀ k`. -/
  toFinsupp : ℤ →₀ k

namespace WittVBeta

section Zero
variable {k : Type*} [Zero k] {β : k}
/-- Equivalence between `ℤ →₀ k` and `WittVBeta k β`. -/
def ofFinsupp : (ℤ →₀ k) ≃ WittVBeta k β := ⟨mk, toFinsupp, fun _ ↦ by rfl, fun _ ↦ by rfl⟩
instance instZero : Zero (WittVBeta k β) := ofFinsupp.symm.zero
instance instInhabited : Inhabited (WittVBeta k β) := ⟨0⟩
instance instSubsingleton [Subsingleton k] : Subsingleton (WittVBeta k β) :=
  ofFinsupp.symm.injective.subsingleton
/-- Underlying `Finsupp` of `0 : WittVBeta k β`. -/
@[simp] theorem toFinsupp_zero : (0 : WittVBeta k β).toFinsupp = 0 := by rfl
end Zero

section AddCommGroup
variable {k : Type*} [AddCommGroup k] {β : k}
instance instAddCommGroup : AddCommGroup (WittVBeta k β) := ofFinsupp.symm.addCommGroup
instance instNontrivial [Nontrivial k] : Nontrivial (WittVBeta k β) :=
  (ofFinsupp (k := k) (β := β)).injective.nontrivial
/-- Underlying `Finsupp` of `u + v` in `WittVBeta k β`. -/
@[simp] theorem toFinsupp_add (u v : WittVBeta k β) :
    (u + v).toFinsupp = u.toFinsupp + v.toFinsupp := by rfl
/-- Underlying `Finsupp` of `-v` in `WittVBeta k β`. -/
@[simp] theorem toFinsupp_neg (v : WittVBeta k β) : (-v).toFinsupp = -v.toFinsupp := by rfl
/-- Underlying `Finsupp` of `u - v` in `WittVBeta k β`. -/
@[simp] theorem toFinsupp_sub (u v : WittVBeta k β) :
    (u - v).toFinsupp = u.toFinsupp - v.toFinsupp := by rfl
end AddCommGroup

section Module
variable {k : Type*} [Ring k] {β : k}
instance instModule : Module k (WittVBeta k β) :=
  ({ toFun := toFinsupp, invFun := ofFinsupp, left_inv := fun _ ↦ by rfl,
     right_inv := fun _ ↦ by rfl, map_add' := fun _ _ ↦ by rfl } :
      WittVBeta k β ≃+ (ℤ →₀ k)).module k
/-- Underlying `Finsupp` of `r • v` in `WittVBeta k β`. -/
@[simp] theorem toFinsupp_smul (r : k) (v : WittVBeta k β) :
    (r • v).toFinsupp = r • v.toFinsupp := by rfl
variable (k β) in
/-- `k`-linear equivalence `WittVBeta k β ≃ₗ[k] (ℤ →₀ k)`. -/
def toFinsuppEquiv : WittVBeta k β ≃ₗ[k] (ℤ →₀ k) :=
  { toFun := toFinsupp, invFun := ofFinsupp, left_inv := fun _ ↦ by rfl,
    right_inv := fun _ ↦ by rfl, map_add' := fun _ _ ↦ by rfl,
    map_smul' := fun _ _ ↦ by rfl }
/-- Evaluating `WittVBeta.toFinsuppEquiv` extracts `toFinsupp`. -/
@[simp] theorem toFinsuppEquiv_apply (v : WittVBeta k β) :
    toFinsuppEquiv k β v = v.toFinsupp := by rfl
end Module

end WittVBeta

private def vBetaCoeff {k : Type*} [CommRing k] (β : k) (m i : ℤ) : k :=
  if m + i = 0 then -(m : k) * (β + (m : k)) else (i : k)

private lemma vBetaCoeff_lie {k : Type*} [CommRing k] (β : k) (m n i : ℤ) :
    vBetaCoeff β n i * vBetaCoeff β m (n + i) -
      vBetaCoeff β m i * vBetaCoeff β n (m + i) =
      ((n - m : ℤ) : k) * vBetaCoeff β (m + n) i := by
  by_cases hmni : m + n + i = 0
  · have hterm : ∀ a b : ℤ, a + b + i = 0 →
        vBetaCoeff β b i * vBetaCoeff β a (b + i) =
          -((a + b : ℤ) : k) * (-(a : k) * (β + (a : k))) := fun a b hab ↦ by
      by_cases h0 : b + i = 0
      · have ha0 : a = 0 := by omega
        subst ha0; simp [vBetaCoeff, h0]
      · have h1 : vBetaCoeff β b i = (i : k) := by simp [vBetaCoeff, h0]
        have h2 : vBetaCoeff β a (b + i) = -(a : k) * (β + (a : k)) := by
          simp [vBetaCoeff, show a + (b + i) = 0 by omega]
        have hi_eq : (i : k) = -((a + b : ℤ) : k) :=
          (congrArg (Int.cast : ℤ → k) (show i = -(a + b) by omega)).trans (Int.cast_neg _)
        rw [h1, h2, hi_eq]
    have h3 : vBetaCoeff β (m + n) i = -((m + n : ℤ) : k) * (β + ((m + n : ℤ) : k)) := by
      simp [vBetaCoeff, hmni]
    rw [hterm m n hmni, hterm n m (by omega), h3]; push_cast; ring
  · have hterm : ∀ a b : ℤ, a + b + i ≠ 0 →
        vBetaCoeff β b i * vBetaCoeff β a (b + i) = (i : k) * ((b + i : ℤ) : k) := fun a b hab ↦ by
      by_cases h0 : b + i = 0
      · have h1 : vBetaCoeff β a (b + i) = ((b + i : ℤ) : k) := by
          simp [vBetaCoeff, show a + (b + i) ≠ 0 by omega]
        have h2 : ((b + i : ℤ) : k) = 0 := by rw [h0, Int.cast_zero]
        rw [h1, h2, mul_zero, mul_zero]
      · simp [vBetaCoeff, h0, show a + (b + i) ≠ 0 by omega]
    have h3 : vBetaCoeff β (m + n) i = (i : k) := by simp [vBetaCoeff, hmni]
    rw [hterm m n hmni, hterm n m (by omega), h3]; push_cast; ring

instance instBracketWittVBeta {k : Type*} [CommRing k] {β : k} :
    Bracket (WittAlgebra k) (WittVBeta k β) :=
  ⟨fun x v ↦ ⟨gradedAction
    (fun m i ↦ if m + i = 0 then -(m : k) * (β + (m : k)) else (i : k))
    ((wittBasis k).repr x) v.toFinsupp⟩⟩

instance instLieRingModuleWittVBeta {k : Type*} [CommRing k] {β : k} :
    LieRingModule (WittAlgebra k) (WittVBeta k β) where
  add_lie _ _ _ := by exact WittVBeta.ext (gradedAction_witt_add_left (vBetaCoeff β) _ _ _)
  lie_add _ _ _ := by exact WittVBeta.ext (gradedAction_add_right (vBetaCoeff β) _ _ _)
  leibniz_lie _ _ _ := by
    exact WittVBeta.ext (gradedAction_witt_leibniz (vBetaCoeff β) (vBetaCoeff_lie β) _ _ _)

instance instLieModuleWittVBeta {k : Type*} [CommRing k] {β : k} :
    LieModule k (WittAlgebra k) (WittVBeta k β) where
  smul_lie _ _ _ := by exact WittVBeta.ext (gradedAction_witt_smul_left (vBetaCoeff β) _ _ _)
  lie_smul _ _ _ := by exact WittVBeta.ext (gradedAction_smul_right (vBetaCoeff β) _ _ _)

/-- Basis `{v_i | i ∈ ℤ}` of `WittVBeta k β`. -/
def vBetaBasis (k : Type*) [Ring k] (β : k) : Module.Basis ℤ k (WittVBeta k β) :=
  Module.Basis.ofRepr (WittVBeta.toFinsuppEquiv k β)

/-- Standard basis vector `v_i` in `WittVBeta k β`. -/
def vBeta {k : Type*} [Zero k] [One k] {β : k} (i : ℤ) : WittVBeta k β := ⟨Finsupp.single i 1⟩

/-- Definitional unfolding of `vBeta`. -/
theorem vBeta_def {k : Type*} [Zero k] [One k] {β : k} (i : ℤ) :
    (vBeta i : WittVBeta k β) = ⟨Finsupp.single i 1⟩ := by rfl

/-- Underlying `Finsupp` of `vBeta i`. -/
@[simp] theorem toFinsupp_vBeta {k : Type*} [Zero k] [One k] {β : k} (i : ℤ) :
    (vBeta i : WittVBeta k β).toFinsupp = Finsupp.single i 1 := by rfl

/-- Evaluating `vBetaBasis k β` at `i` yields `vBeta i`. -/
@[simp] theorem vBetaBasis_apply {k : Type*} [Ring k] (β : k) (i : ℤ) :
    vBetaBasis k β i = vBeta i := by rw [vBetaBasis, Module.Basis.coe_ofRepr]; rfl

/-- Expansion of `v : WittVBeta k β` in the basis `{vBeta i | i ∈ ℤ}`. -/
theorem vBeta_eq_sum {k : Type*} [CommRing k] {β : k} (v : WittVBeta k β) :
    v = v.toFinsupp.sum fun i a ↦ a • vBeta i := by
  apply WittVBeta.ext
  have hv : (v.toFinsupp.sum fun i a ↦ a • (vBeta i : WittVBeta k β)).toFinsupp =
      v.toFinsupp.sum fun i a ↦ Finsupp.single i a := by
    rw [← WittVBeta.toFinsuppEquiv_apply (k := k) (β := β), map_finsuppSum]
    exact Finsupp.sum_congr fun i a ↦ by
      rw [WittVBeta.toFinsuppEquiv_apply, WittVBeta.toFinsupp_smul, toFinsupp_vBeta,
        Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hv, Finsupp.sum_single]

/-- Every basis vector `vBeta i` is nonzero over a nontrivial ring. -/
theorem vBeta_ne_zero {k : Type*} [Zero k] [One k] [NeZero (1 : k)] {β : k} (i : ℤ) :
    (vBeta i : WittVBeta k β) ≠ 0 := fun h ↦ (one_ne_zero : (1 : k) ≠ 0) <| by
  simpa using congrArg (fun v : WittVBeta k β ↦ v.toFinsupp i) h

/-- Action of `W m` on `vBeta i` in `WittVBeta k β`. -/
@[simp] theorem lie_vBeta {k : Type*} [CommRing k] {β : k} (m i : ℤ) :
    ⁅(W m : WittAlgebra k), (vBeta i : WittVBeta k β)⁆ =
      if m + i = 0 then (-(m : k) * (β + (m : k))) • vBeta 0
      else (i : k) • vBeta (m + i) := by
  apply WittVBeta.ext
  have hact : ⁅(W m : WittAlgebra k), (vBeta i : WittVBeta k β)⁆.toFinsupp =
      gradedAction (vBetaCoeff β) ((wittBasis k).repr (W m : WittAlgebra k))
        (vBeta i : WittVBeta k β).toFinsupp := by rfl
  rw [hact, wittBasis_repr_W, toFinsupp_vBeta, gradedAction_single, mul_one, mul_one]
  by_cases h : m + i = 0 <;> simp [vBetaCoeff, h]

/-- Action of `W m` on `vBeta i` when `m + i ≠ 0`. -/
theorem lie_vBeta_of_add_ne_zero {k : Type*} [CommRing k] {β : k} {m i : ℤ} (h : m + i ≠ 0) :
    ⁅(W m : WittAlgebra k), (vBeta i : WittVBeta k β)⁆ = (i : k) • vBeta (m + i) := by
  rw [lie_vBeta, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 h)]

/-- Action of `W i` on `vBeta (-i)`. -/
theorem lie_vBeta_neg {k : Type*} [CommRing k] {β : k} (i : ℤ) :
    ⁅(W i : WittAlgebra k), (vBeta (-i) : WittVBeta k β)⁆ =
      (-(i : k) * (β + (i : k))) • vBeta 0 := by
  rw [lie_vBeta, ite_eq_left_iff.mpr (fun h ↦ absurd (add_neg_cancel i) h)]

/-- `W 0` acts on `vBeta i` with weight `i`. -/
theorem lie_W_zero_vBeta {k : Type*} [CommRing k] {β : k} (i : ℤ) :
    ⁅(W 0 : WittAlgebra k), (vBeta i : WittVBeta k β)⁆ = (i : k) • vBeta i := by
  rw [lie_vBeta]
  split_ifs with hi
  · have hi0 : i = 0 := by omega
    subst hi0; simp
  · simp

/-- Coordinate formula for `⁅W 0, v⁆` in `WittVBeta k β`. -/
@[simp] theorem lie_W_zero_vBeta_toFinsupp {k : Type*} [CommRing k] {β : k}
    (v : WittVBeta k β) (i : ℤ) :
    ⁅(W 0 : WittAlgebra k), v⁆.toFinsupp i = (i : k) * v.toFinsupp i := by
  have hact : ⁅(W 0 : WittAlgebra k), v⁆.toFinsupp i =
      gradedAction (vBetaCoeff β) ((wittBasis k).repr (W 0 : WittAlgebra k))
        v.toFinsupp i := by rfl
  rw [hact, gradedAction_apply, wittBasis_repr_W, Finsupp.sum_single_index (by simp), one_mul,
    sub_zero]
  by_cases hi : i = 0
  · subst hi; simp [vBetaCoeff]
  · simp [vBetaCoeff, hi]

/-- `WittVBeta k β` is a weight representation of `WittAlgebra k`. -/
theorem isWittWeightRep_vBeta {k : Type*} [CommRing k] (β : k) :
    IsWittWeightRep k (WittVBeta k β) := by
  rw [isWittWeightRep_iff, eq_top_iff]; intro v _; rw [vBeta_eq_sum v]
  exact Submodule.finsuppSum_mem _ _ _ _ fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.mem_iSup_of_mem (i : k) (mem_wittWeightSpace_iff.mpr (lie_W_zero_vBeta i)))

end VBeta

section VAlphaBeta

/-- Representation `V_{α,β}` of `WittAlgebra k` on `ℤ →₀ k`, with
`W_m v_i = (α + i + m β) v_{m + i}`. -/
@[ext]
structure WittVAlphaBeta (k : Type*) [Zero k] (α β : k) where
  /-- Coordinate representation of a vector in `V_{α,β}` in `ℤ →₀ k`. -/
  toFinsupp : ℤ →₀ k

namespace WittVAlphaBeta

section Zero
variable {k : Type*} [Zero k] {α β : k}
/-- Equivalence between `ℤ →₀ k` and `WittVAlphaBeta k α β`. -/
def ofFinsupp : (ℤ →₀ k) ≃ WittVAlphaBeta k α β :=
  ⟨mk, toFinsupp, fun _ ↦ by rfl, fun _ ↦ by rfl⟩
instance instZero : Zero (WittVAlphaBeta k α β) := ofFinsupp.symm.zero
instance instInhabited : Inhabited (WittVAlphaBeta k α β) := ⟨0⟩
instance instSubsingleton [Subsingleton k] : Subsingleton (WittVAlphaBeta k α β) :=
  ofFinsupp.symm.injective.subsingleton
/-- Underlying `Finsupp` of `0 : WittVAlphaBeta k α β`. -/
@[simp] theorem toFinsupp_zero : (0 : WittVAlphaBeta k α β).toFinsupp = 0 := by rfl
end Zero

section AddCommGroup
variable {k : Type*} [AddCommGroup k] {α β : k}
instance instAddCommGroup : AddCommGroup (WittVAlphaBeta k α β) := ofFinsupp.symm.addCommGroup
instance instNontrivial [Nontrivial k] : Nontrivial (WittVAlphaBeta k α β) :=
  (ofFinsupp (k := k) (α := α) (β := β)).injective.nontrivial
/-- Underlying `Finsupp` of `u + v` in `WittVAlphaBeta k α β`. -/
@[simp] theorem toFinsupp_add (u v : WittVAlphaBeta k α β) :
    (u + v).toFinsupp = u.toFinsupp + v.toFinsupp := by rfl
/-- Underlying `Finsupp` of `-v` in `WittVAlphaBeta k α β`. -/
@[simp] theorem toFinsupp_neg (v : WittVAlphaBeta k α β) :
    (-v).toFinsupp = -v.toFinsupp := by rfl
/-- Underlying `Finsupp` of `u - v` in `WittVAlphaBeta k α β`. -/
@[simp] theorem toFinsupp_sub (u v : WittVAlphaBeta k α β) :
    (u - v).toFinsupp = u.toFinsupp - v.toFinsupp := by rfl
end AddCommGroup

section Module
variable {k : Type*} [Ring k] {α β : k}
instance instModule : Module k (WittVAlphaBeta k α β) :=
  ({ toFun := toFinsupp, invFun := ofFinsupp, left_inv := fun _ ↦ by rfl,
     right_inv := fun _ ↦ by rfl, map_add' := fun _ _ ↦ by rfl } :
      WittVAlphaBeta k α β ≃+ (ℤ →₀ k)).module k
/-- Underlying `Finsupp` of `r • v` in `WittVAlphaBeta k α β`. -/
@[simp] theorem toFinsupp_smul (r : k) (v : WittVAlphaBeta k α β) :
    (r • v).toFinsupp = r • v.toFinsupp := by rfl
variable (k α β) in
/-- `k`-linear equivalence `WittVAlphaBeta k α β ≃ₗ[k] (ℤ →₀ k)`. -/
def toFinsuppEquiv : WittVAlphaBeta k α β ≃ₗ[k] (ℤ →₀ k) :=
  { toFun := toFinsupp, invFun := ofFinsupp, left_inv := fun _ ↦ by rfl,
    right_inv := fun _ ↦ by rfl, map_add' := fun _ _ ↦ by rfl,
    map_smul' := fun _ _ ↦ by rfl }
/-- Evaluating `WittVAlphaBeta.toFinsuppEquiv` extracts `toFinsupp`. -/
@[simp] theorem toFinsuppEquiv_apply (v : WittVAlphaBeta k α β) :
    toFinsuppEquiv k α β v = v.toFinsupp := by rfl
end Module

end WittVAlphaBeta

private def vAlphaBetaCoeff {k : Type*} [CommRing k] (α β : k) (m i : ℤ) : k :=
  α + (i : k) + (m : k) * β

private lemma vAlphaBetaCoeff_lie {k : Type*} [CommRing k] (α β : k) (m n i : ℤ) :
    vAlphaBetaCoeff α β n i * vAlphaBetaCoeff α β m (n + i) -
      vAlphaBetaCoeff α β m i * vAlphaBetaCoeff α β n (m + i) =
      ((n - m : ℤ) : k) * vAlphaBetaCoeff α β (m + n) i := by
  simp only [vAlphaBetaCoeff]; push_cast; ring

instance instBracketWittVAlphaBeta {k : Type*} [CommRing k] {α β : k} :
    Bracket (WittAlgebra k) (WittVAlphaBeta k α β) :=
  ⟨fun x v ↦ ⟨gradedAction (fun m i ↦ α + (i : k) + (m : k) * β)
    ((wittBasis k).repr x) v.toFinsupp⟩⟩

instance instLieRingModuleWittVAlphaBeta {k : Type*} [CommRing k] {α β : k} :
    LieRingModule (WittAlgebra k) (WittVAlphaBeta k α β) where
  add_lie _ _ _ := by
    exact WittVAlphaBeta.ext (gradedAction_witt_add_left (vAlphaBetaCoeff α β) _ _ _)
  lie_add _ _ _ := by exact WittVAlphaBeta.ext (gradedAction_add_right (vAlphaBetaCoeff α β) _ _ _)
  leibniz_lie _ _ _ := by
    exact WittVAlphaBeta.ext
      (gradedAction_witt_leibniz (vAlphaBetaCoeff α β) (vAlphaBetaCoeff_lie α β) _ _ _)

instance instLieModuleWittVAlphaBeta {k : Type*} [CommRing k] {α β : k} :
    LieModule k (WittAlgebra k) (WittVAlphaBeta k α β) where
  smul_lie _ _ _ := by
    exact WittVAlphaBeta.ext (gradedAction_witt_smul_left (vAlphaBetaCoeff α β) _ _ _)
  lie_smul _ _ _ := by
    exact WittVAlphaBeta.ext (gradedAction_smul_right (vAlphaBetaCoeff α β) _ _ _)

/-- Basis `{v_i | i ∈ ℤ}` of `WittVAlphaBeta k α β`. -/
def vAlphaBetaBasis (k : Type*) [Ring k] (α β : k) :
    Module.Basis ℤ k (WittVAlphaBeta k α β) :=
  Module.Basis.ofRepr (WittVAlphaBeta.toFinsuppEquiv k α β)

/-- Standard basis vector `v_i` in `WittVAlphaBeta k α β`. -/
def vAlphaBeta {k : Type*} [Zero k] [One k] {α β : k} (i : ℤ) : WittVAlphaBeta k α β :=
  ⟨Finsupp.single i 1⟩

/-- Definitional unfolding of `vAlphaBeta`. -/
theorem vAlphaBeta_def {k : Type*} [Zero k] [One k] {α β : k} (i : ℤ) :
    (vAlphaBeta i : WittVAlphaBeta k α β) = ⟨Finsupp.single i 1⟩ := by rfl

/-- Underlying `Finsupp` of `vAlphaBeta i`. -/
@[simp] theorem toFinsupp_vAlphaBeta {k : Type*} [Zero k] [One k] {α β : k} (i : ℤ) :
    (vAlphaBeta i : WittVAlphaBeta k α β).toFinsupp = Finsupp.single i 1 := by rfl

/-- Evaluating `vAlphaBetaBasis k α β` at `i` yields `vAlphaBeta i`. -/
@[simp] theorem vAlphaBetaBasis_apply {k : Type*} [Ring k] (α β : k) (i : ℤ) :
    vAlphaBetaBasis k α β i = vAlphaBeta i := by
  rw [vAlphaBetaBasis, Module.Basis.coe_ofRepr]; rfl

/-- Expansion of `v : WittVAlphaBeta k α β` in the basis `{vAlphaBeta i | i ∈ ℤ}`. -/
theorem vAlphaBeta_eq_sum {k : Type*} [CommRing k] {α β : k} (v : WittVAlphaBeta k α β) :
    v = v.toFinsupp.sum fun i a ↦ a • vAlphaBeta i := by
  apply WittVAlphaBeta.ext
  have hv : (v.toFinsupp.sum fun i a ↦ a • (vAlphaBeta i : WittVAlphaBeta k α β)).toFinsupp =
      v.toFinsupp.sum fun i a ↦ Finsupp.single i a := by
    rw [← WittVAlphaBeta.toFinsuppEquiv_apply (k := k) (α := α) (β := β), map_finsuppSum]
    exact Finsupp.sum_congr fun i a ↦ by
      rw [WittVAlphaBeta.toFinsuppEquiv_apply, WittVAlphaBeta.toFinsupp_smul, toFinsupp_vAlphaBeta,
        Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hv, Finsupp.sum_single]

/-- Every basis vector `vAlphaBeta i` is nonzero over a nontrivial ring. -/
theorem vAlphaBeta_ne_zero {k : Type*} [Zero k] [One k] [NeZero (1 : k)] {α β : k} (i : ℤ) :
    (vAlphaBeta i : WittVAlphaBeta k α β) ≠ 0 := fun h ↦ (one_ne_zero : (1 : k) ≠ 0) <| by
  simpa using congrArg (fun v : WittVAlphaBeta k α β ↦ v.toFinsupp i) h

/-- Action of `W m` on `vAlphaBeta i`: `⁅W m, v_i⁆ = (α + i + m β) • v_{m + i}`. -/
@[simp] theorem lie_vAlphaBeta {k : Type*} [CommRing k] {α β : k} (m i : ℤ) :
    ⁅(W m : WittAlgebra k), (vAlphaBeta i : WittVAlphaBeta k α β)⁆ =
      (α + (i : k) + (m : k) * β) • vAlphaBeta (m + i) := by
  apply WittVAlphaBeta.ext
  have hact : ⁅(W m : WittAlgebra k), (vAlphaBeta i : WittVAlphaBeta k α β)⁆.toFinsupp =
      gradedAction (vAlphaBetaCoeff α β) ((wittBasis k).repr (W m : WittAlgebra k))
        (vAlphaBeta i : WittVAlphaBeta k α β).toFinsupp := by rfl
  rw [hact, wittBasis_repr_W, toFinsupp_vAlphaBeta, gradedAction_single, mul_one, mul_one]
  simp [vAlphaBetaCoeff]

/-- `W 0` acts on `vAlphaBeta i` with weight `α + i`. -/
theorem lie_W_zero_vAlphaBeta {k : Type*} [CommRing k] {α β : k} (i : ℤ) :
    ⁅(W 0 : WittAlgebra k), (vAlphaBeta i : WittVAlphaBeta k α β)⁆ =
      (α + (i : k)) • vAlphaBeta i := by simp

/-- Coordinate formula for `⁅W 0, v⁆` in `WittVAlphaBeta k α β`. -/
@[simp] theorem lie_W_zero_vAlphaBeta_toFinsupp {k : Type*} [CommRing k] {α β : k}
    (v : WittVAlphaBeta k α β) (i : ℤ) :
    ⁅(W 0 : WittAlgebra k), v⁆.toFinsupp i = (α + (i : k)) * v.toFinsupp i := by
  have hact : ⁅(W 0 : WittAlgebra k), v⁆.toFinsupp i =
      gradedAction (vAlphaBetaCoeff α β) ((wittBasis k).repr (W 0 : WittAlgebra k))
        v.toFinsupp i := by rfl
  rw [hact, gradedAction_apply, wittBasis_repr_W, Finsupp.sum_single_index (by simp), one_mul,
    sub_zero]
  simp [vAlphaBetaCoeff]

/-- `WittVAlphaBeta k α β` is a weight representation of `WittAlgebra k`. -/
theorem isWittWeightRep_vAlphaBeta {k : Type*} [CommRing k] (α β : k) :
    IsWittWeightRep k (WittVAlphaBeta k α β) := by
  rw [isWittWeightRep_iff, eq_top_iff]; intro v _; rw [vAlphaBeta_eq_sum v]
  exact Submodule.finsuppSum_mem _ _ _ _ fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.mem_iSup_of_mem (α + (i : k))
      (mem_wittWeightSpace_iff.mpr (lie_W_zero_vAlphaBeta i)))

/-- Integer shift isomorphism `WittVAlphaBeta k α β ≃ₗ⁅k, WittAlgebra k⁆
WittVAlphaBeta k (α + n) β` sending `v_i ↦ v_{i - n}`. -/
def wittVAlphaBetaShiftEquiv {k : Type*} [CommRing k] (α β : k) (n : ℤ) :
    WittVAlphaBeta k α β ≃ₗ⁅k, WittAlgebra k⁆ WittVAlphaBeta k (α + (n : k)) β where
  toFun v := ⟨v.toFinsupp.mapDomain (· - n)⟩
  invFun w := ⟨w.toFinsupp.mapDomain (· + n)⟩
  left_inv v := by
    apply WittVAlphaBeta.ext; dsimp only
    rw [← Finsupp.mapDomain_comp, show ((· + n) ∘ (· - n)) = id by ext i; dsimp; omega,
      Finsupp.mapDomain_id]
  right_inv w := by
    apply WittVAlphaBeta.ext; dsimp only
    rw [← Finsupp.mapDomain_comp, show ((· - n) ∘ (· + n)) = id by ext i; dsimp; omega,
      Finsupp.mapDomain_id]
  map_add' _ _ := by exact WittVAlphaBeta.ext (by simp [Finsupp.mapDomain_add])
  map_smul' _ _ := by exact WittVAlphaBeta.ext (by simp [Finsupp.mapDomain_smul])
  map_lie' {x v} := by
    let F : WittVAlphaBeta k α β →ₗ[k] WittVAlphaBeta k (α + (n : k)) β :=
      { toFun := fun w ↦ ⟨w.toFinsupp.mapDomain (· - n)⟩
        map_add' := fun _ _ ↦ WittVAlphaBeta.ext (by simp [Finsupp.mapDomain_add])
        map_smul' := fun _ _ ↦ WittVAlphaBeta.ext (by simp [Finsupp.mapDomain_smul]) }
    let L₁ : WittAlgebra k →ₗ[k] WittVAlphaBeta k (α + (n : k)) β :=
      { toFun := fun z ↦ F ⁅z, v⁆
        map_add' := fun z₁ z₂ ↦ by rw [add_lie, map_add]
        map_smul' := fun r z ↦ by rw [RingHom.id_apply, smul_lie, map_smul] }
    let L₂ : WittAlgebra k →ₗ[k] WittVAlphaBeta k (α + (n : k)) β :=
      { toFun := fun z ↦ ⁅z, F v⁆
        map_add' := fun z₁ z₂ ↦ by rw [add_lie]
        map_smul' := fun r z ↦ by rw [RingHom.id_apply, smul_lie] }
    refine LinearMap.congr_fun (witt_linearMap_ext (F := L₁) (G := L₂) fun m ↦ ?_) x
    change F ⁅(W m : WittAlgebra k), v⁆ = ⁅(W m : WittAlgebra k), F v⁆
    rcases v with ⟨fv⟩
    induction fv using Finsupp.induction_linear with
    | zero => rw [show (⟨0⟩ : WittVAlphaBeta k α β) = 0 by rfl, lie_zero, map_zero, lie_zero]
    | add g₁ g₂ ih₁ ih₂ =>
      simp only [show (⟨g₁ + g₂⟩ : WittVAlphaBeta k α β) = ⟨g₁⟩ + ⟨g₂⟩ by rfl, lie_add,
        map_add, ih₁, ih₂]
    | single i b =>
      have hi : (⟨Finsupp.single i b⟩ : WittVAlphaBeta k α β) = b • vAlphaBeta i := by
        apply WittVAlphaBeta.ext; simp
      have hF : ∀ j : ℤ, F (vAlphaBeta j) = vAlphaBeta (j - n) := fun j ↦ by
        apply WittVAlphaBeta.ext; simp [F]
      simp only [hi, lie_smul, map_smul, lie_vAlphaBeta, hF,
        show m + i - n = m + (i - n) by omega]
      congr 1; congr 1; push_cast; ring

/-- Every complex `WittVAlphaBeta ℂ α β` is isomorphic to some `WittVAlphaBeta ℂ α₀ β` with
`0 ≤ α₀.re < 1`. -/
theorem exists_normalized_wittVAlphaBeta_equiv (α β : ℂ) :
    ∃ α₀ : ℂ, (0 ≤ α₀.re ∧ α₀.re < 1) ∧
      Nonempty (WittVAlphaBeta ℂ α β ≃ₗ⁅ℂ, WittAlgebra ℂ⁆ WittVAlphaBeta ℂ α₀ β) := by
  refine ⟨α + ((-⌊α.re⌋ : ℤ) : ℂ), ⟨?_, ?_⟩, ⟨wittVAlphaBetaShiftEquiv α β (-⌊α.re⌋)⟩⟩ <;>
    simp only [Complex.add_re, Int.cast_neg, Complex.neg_re, Complex.intCast_re]
  · linarith [Int.floor_le α.re]
  · linarith [Int.lt_floor_add_one α.re]

end VAlphaBeta

end RepresentationFamilies

section Automorphisms

section ExplicitAutos

variable {k : Type*} [CommRing k]

private def wittDiagLinear (s : ℤ → ℤ) (c : ℤ → k) : WittAlgebra k →ₗ[k] WittAlgebra k :=
  (wittBasis k).constr k fun n ↦ c n • W (s n)

private lemma wittDiagLinear_W (s : ℤ → ℤ) (c : ℤ → k) (n : ℤ) :
    wittDiagLinear s c (W n : WittAlgebra k) = c n • W (s n) := by
  rw [wittDiagLinear, ← wittBasis_apply, Module.Basis.constr_basis]

private lemma wittDiagLinear_comp_eq_id (s s' : ℤ → ℤ) (c c' : ℤ → k)
    (hs : ∀ n, s' (s n) = n) (hc : ∀ n, c' (s n) * c n = 1) (x : WittAlgebra k) :
    wittDiagLinear s' c' (wittDiagLinear s c x) = x := by
  change ((wittDiagLinear s' c').comp (wittDiagLinear s c)) x =
    (LinearMap.id : WittAlgebra k →ₗ[k] WittAlgebra k) x
  refine LinearMap.congr_fun (witt_linearMap_ext (k := k) fun n ↦ ?_) x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, wittDiagLinear_W, map_smul,
    smul_smul, hs n, mul_comm (c n), hc n, one_smul]

/-- Rescaling Lie algebra automorphism `W_n ↦ (a ^ n : k) • W_n` of `WittAlgebra k`. -/
def wittScaleLieEquiv (a : kˣ) : WittAlgebra k ≃ₗ⁅k⁆ WittAlgebra k where
  toFun := wittDiagLinear (fun n ↦ n) (fun n ↦ ((a ^ n : kˣ) : k))
  invFun := wittDiagLinear (fun n ↦ n) (fun n ↦ ((a⁻¹ ^ n : kˣ) : k))
  left_inv x := wittDiagLinear_comp_eq_id _ _ _ _ (fun _ ↦ rfl) (fun n ↦ by
    rw [← Units.val_mul, ← mul_zpow, inv_mul_cancel, one_zpow, Units.val_one]) x
  right_inv x := wittDiagLinear_comp_eq_id _ _ _ _ (fun _ ↦ rfl) (fun n ↦ by
    rw [← Units.val_mul, ← mul_zpow, mul_inv_cancel, one_zpow, Units.val_one]) x
  map_add' x y := (wittDiagLinear (fun n ↦ n) (fun n ↦ ((a ^ n : kˣ) : k))).map_add x y
  map_smul' r x := (wittDiagLinear (fun n ↦ n) (fun n ↦ ((a ^ n : kˣ) : k))).map_smul r x
  map_lie' {x y} := by
    refine witt_map_lie_of_W (wittDiagLinear (fun n ↦ n) (fun n ↦ ((a ^ n : kˣ) : k)))
      (fun m n ↦ ?_) x y
    rw [wittBracket_W, map_smul, wittDiagLinear_W, wittDiagLinear_W, wittDiagLinear_W,
      smul_lie, lie_smul, wittBracket_W, smul_smul, smul_smul, smul_smul,
      ← Units.val_mul, ← zpow_add]
    congr 1; ring

/-- Evaluating `wittScaleLieEquiv a` on `W n` gives `(a ^ n : k) • W n`. -/
@[simp] theorem wittScaleLieEquiv_W (a : kˣ) (n : ℤ) :
    wittScaleLieEquiv a (W n : WittAlgebra k) = ((a ^ n : kˣ) : k) • W n :=
  wittDiagLinear_W (fun i ↦ i) (fun i ↦ ((a ^ i : kˣ) : k)) n

/-- Flip-and-rescale Lie algebra automorphism `W_n ↦ -(a ^ n : k) • W_{-n}` of
`WittAlgebra k`. -/
def wittNegFlipLieEquiv (a : kˣ) : WittAlgebra k ≃ₗ⁅k⁆ WittAlgebra k where
  toFun := wittDiagLinear Neg.neg (fun n ↦ -((a ^ n : kˣ) : k))
  invFun := wittDiagLinear Neg.neg (fun n ↦ -((a ^ n : kˣ) : k))
  left_inv x := wittDiagLinear_comp_eq_id Neg.neg Neg.neg _ _ neg_neg (fun n ↦ by
    rw [neg_mul_neg, zpow_neg, ← Units.val_mul, inv_mul_cancel, Units.val_one]) x
  right_inv x := wittDiagLinear_comp_eq_id Neg.neg Neg.neg _ _ neg_neg (fun n ↦ by
    rw [neg_mul_neg, zpow_neg, ← Units.val_mul, inv_mul_cancel, Units.val_one]) x
  map_add' x y := (wittDiagLinear Neg.neg (fun n ↦ -((a ^ n : kˣ) : k))).map_add x y
  map_smul' r x := (wittDiagLinear Neg.neg (fun n ↦ -((a ^ n : kˣ) : k))).map_smul r x
  map_lie' {x y} := by
    refine witt_map_lie_of_W (wittDiagLinear Neg.neg (fun n ↦ -((a ^ n : kˣ) : k)))
      (fun m n ↦ ?_) x y
    rw [wittBracket_W, map_smul, wittDiagLinear_W, wittDiagLinear_W, wittDiagLinear_W,
      smul_lie, lie_smul, wittBracket_W, smul_smul, smul_smul, smul_smul,
      show -(m + n) = -m + -n by ring, zpow_add, Units.val_mul]
    congr 1; push_cast; ring

/-- Evaluating `wittNegFlipLieEquiv a` on `W n` gives `-(a ^ n : k) • W (-n)`. -/
@[simp] theorem wittNegFlipLieEquiv_W (a : kˣ) (n : ℤ) :
    wittNegFlipLieEquiv a (W n : WittAlgebra k) = -((a ^ n : kˣ) : k) • W (-n) :=
  wittDiagLinear_W Neg.neg (fun i ↦ -((a ^ i : kˣ) : k)) n

end ExplicitAutos

section Classification

private lemma wittNegFlip_one_repr {k : Type*} [CommRing k] (x : WittAlgebra k) (j : ℤ) :
    (wittBasis k).repr (wittNegFlipLieEquiv (1 : kˣ) x) j = -((wittBasis k).repr x (-j)) := by
  let L₁ : WittAlgebra k →ₗ[k] k :=
    { toFun := fun z ↦ (wittBasis k).repr (wittNegFlipLieEquiv (1 : kˣ) z) j
      map_add' := fun z₁ z₂ ↦ by rw [map_add, map_add, Finsupp.add_apply]
      map_smul' := fun r z ↦ by
        rw [RingHom.id_apply, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul] }
  let L₂ : WittAlgebra k →ₗ[k] k :=
    { toFun := fun z ↦ -((wittBasis k).repr z (-j))
      map_add' := fun z₁ z₂ ↦ by rw [map_add, Finsupp.add_apply, neg_add]
      map_smul' := fun r z ↦ by
        simp only [RingHom.id_apply, map_smul, Finsupp.smul_apply, smul_neg] }
  refine LinearMap.congr_fun (witt_linearMap_ext (F := L₁) (G := L₂) fun n ↦ ?_) x
  change (wittBasis k).repr (wittNegFlipLieEquiv (1 : kˣ) (W n)) j =
    -((wittBasis k).repr (W n) (-j))
  rw [wittNegFlipLieEquiv_W, one_zpow, Units.val_one, map_smul, wittBasis_repr_W, wittBasis_repr_W,
    Finsupp.smul_single, smul_eq_mul, mul_one]
  by_cases h : j = -n
  · subst h; simp
  · simp [h, show -j ≠ n by omega]

private lemma lie_coeff_extreme {k : Type*} [CommRing k] {x y : WittAlgebra k} {M N : ℤ}
    (hxy : ∀ m ∈ ((wittBasis k).repr x).support, ∀ n ∈ ((wittBasis k).repr y).support,
      m ≠ M → m + n ≠ M + N) :
    (wittBasis k).repr ⁅x, y⁆ (M + N) =
      ((N - M : ℤ) : k) * ((wittBasis k).repr x M * (wittBasis k).repr y N) := by
  let L : WittAlgebra k →ₗ[k] WittAlgebra k →ₗ[k] k :=
    { toFun := fun u ↦
        { toFun := fun v ↦ (wittBasis k).repr ⁅u, v⁆ (M + N)
          map_add' := fun v₁ v₂ ↦ by
            rw [lie_add, (wittBasis k).repr.map_add, Finsupp.add_apply]
          map_smul' := fun r v ↦ by
            rw [RingHom.id_apply, lie_smul, map_smul, Finsupp.smul_apply, smul_eq_mul] }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_lie,
          (wittBasis k).repr.map_add, Finsupp.add_apply]
      map_smul' := fun r u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_lie, (wittBasis k).repr.map_smul, Finsupp.smul_apply, smul_eq_mul] }
  have hexp : L x y = ((wittBasis k).repr x).sum fun m a ↦ ((wittBasis k).repr y).sum fun n b ↦
      if m + n = M + N then ((n - m : ℤ) : k) * (a * b) else 0 := by
    conv_lhs => rw [witt_eq_sum_W x]
    rw [map_finsuppSum, Finsupp.sum, LinearMap.sum_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul L, LinearMap.smul_apply]
    conv_lhs => rw [witt_eq_sum_W y, map_finsuppSum (L (W m)), Finsupp.smul_sum, Finsupp.sum]
    conv_rhs => rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul (L (W m)), smul_eq_mul, smul_eq_mul]
    change (wittBasis k).repr x m * ((wittBasis k).repr y n *
      (wittBasis k).repr ⁅(W m : WittAlgebra k), (W n : WittAlgebra k)⁆ (M + N)) = _
    rw [wittBracket_W, map_smul, wittBasis_repr_W, Finsupp.smul_single, smul_eq_mul, mul_one]
    by_cases h : m + n = M + N
    · simp only [h, ↓reduceIte, Finsupp.single_eq_same]; ring
    · simp only [h, ↓reduceIte, Finsupp.single_eq_of_ne (Ne.symm h), mul_zero]
  change L x y = _
  rw [hexp, Finsupp.sum]
  have hterm : ∀ m ∈ ((wittBasis k).repr x).support,
      (((wittBasis k).repr y).sum fun n b ↦
        if m + n = M + N then ((n - m : ℤ) : k) * ((wittBasis k).repr x m * b) else 0) =
      if m = M then ((N - M : ℤ) : k) * ((wittBasis k).repr x M * (wittBasis k).repr y N) else 0 :=
    fun m hm ↦ by
      by_cases hmM : m = M
      · subst hmM
        rw [ite_eq_left rfl, Finsupp.sum]
        by_cases hN : N ∈ ((wittBasis k).repr y).support
        · rw [Finset.sum_eq_single N (fun _ _ h ↦ ite_eq_right (by omega)) (absurd hN),
            ite_eq_left rfl]
        · rw [Finset.sum_eq_zero fun n _ ↦ ite_eq_right (fun h ↦ hN (by rwa [show N = n by omega])),
            Finsupp.notMem_support_iff.mp hN, mul_zero, mul_zero]
      · rw [ite_eq_right hmM, Finsupp.sum]
        exact Finset.sum_eq_zero fun n hn ↦ ite_eq_right (hxy m hm n hn hmM)
  rw [Finset.sum_congr rfl hterm]
  by_cases hM : M ∈ ((wittBasis k).repr x).support
  · rw [Finset.sum_eq_single M (fun m _ hmM ↦ ite_eq_right hmM) (fun h ↦ absurd hM h),
      ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun m hm ↦ ite_eq_right (fun (hmM : m = M) ↦ hM (hmM ▸ hm)),
      Finsupp.notMem_support_iff.mp hM, zero_mul, mul_zero]

private lemma exists_zpow_of_mul_eq {k : Type*} [Field k] (g : ℤ → k)
    (hg0 : ∀ n : ℤ, g n ≠ 0) (hmul : ∀ m n : ℤ, m ≠ n → g (m + n) = g m * g n) :
    ∃ a : kˣ, ∀ n : ℤ, g n = (a : k) ^ n := by
  have hg_zero : g 0 = 1 := by
    have h := hmul 0 1 (by decide)
    rw [zero_add] at h
    exact mul_left_cancel₀ (hg0 1) (by rw [mul_comm, ← h, mul_one])
  have hg2 : g 2 = (g 1) ^ 2 := by
    have h3 : g 3 = g 1 * g 2 := hmul 1 2 (by decide)
    have h4 : g 4 = g 1 * g 3 := hmul 1 3 (by decide)
    have h5a : g 5 = g 2 * g 3 := hmul 2 3 (by decide)
    have h5b : g 5 = g 1 * g 4 := hmul 1 4 (by decide)
    have heq : g 1 * (g 2 * g 2) = g 1 * (g 2 * (g 1) ^ 2) := by
      calc g 1 * (g 2 * g 2) = g 2 * (g 1 * g 2) := by ring
        _ = g 2 * g 3 := by rw [h3]
        _ = g 5 := h5a.symm
        _ = g 1 * g 4 := h5b
        _ = g 1 * (g 1 * (g 1 * g 2)) := by rw [h4, h3]
        _ = g 1 * (g 2 * (g 1) ^ 2) := by ring
    exact mul_left_cancel₀ (hg0 2) (mul_left_cancel₀ (hg0 1) heq) |>.trans (by ring)
  have hnat : ∀ n : ℕ, g (n : ℤ) = (g 1) ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => simp [hg_zero]
      | 1 => simp
      | 2 => simpa using hg2
      | m + 3 =>
        have hstep := hmul 1 ((m + 2 : ℕ) : ℤ) (by omega)
        have hih := ih (m + 2) (by omega)
        rw [show (1 : ℤ) + ((m + 2 : ℕ) : ℤ) = ((m + 3 : ℕ) : ℤ) by push_cast; ring] at hstep
        rw [hstep, hih, ← pow_succ']
  let a : kˣ := Units.mk0 (g 1) (hg0 1)
  refine ⟨a, fun n ↦ ?_⟩
  cases n with
  | ofNat m => simpa [a] using hnat m
  | negSucc m =>
    have hprod := hmul (-(m + 1 : ℤ)) (m + 1 : ℤ) (by omega)
    rw [neg_add_cancel, hg_zero] at hprod
    have hpos : g (m + 1 : ℤ) = (g 1) ^ (m + 1) := by simpa using hnat (m + 1)
    rw [hpos] at hprod
    have heq : g (Int.negSucc m) = ((g 1) ^ (m + 1))⁻¹ := by
      change g (-(m + 1 : ℤ)) = _; exact eq_inv_of_mul_eq_one_left hprod.symm
    rw [heq]; simp [a, zpow_negSucc]

private lemma witt_auto_W_zero_support_nonneg {k : Type*} [Field k] [CharZero k]
    (σ : WittAlgebra k ≃ₗ⁅k⁆ WittAlgebra k) :
    ∀ m ∈ ((wittBasis k).repr (σ (W 0))).support, 0 ≤ m := by
  intro m hm; by_contra! hlt
  have hne : ((wittBasis k).repr (σ (W 0))).support.Nonempty := ⟨m, hm⟩
  let M₀ := ((wittBasis k).repr (σ (W 0))).support.min' hne
  have hM₀_mem := Finset.min'_mem _ hne
  have hM₀_le : ∀ i ∈ ((wittBasis k).repr (σ (W 0))).support, M₀ ≤ i :=
    fun i hi ↦ Finset.min'_le _ i hi
  have hM₀_neg : M₀ < 0 := lt_of_le_of_lt (hM₀_le m hm) hlt
  have hσ_W_ne : ∀ n : ℤ, (wittBasis k).repr (σ (W n)) ≠ 0 := fun n h ↦
    W_ne_zero n (σ.injective (((wittBasis k).repr.injective (by simpa using h)).trans
      (map_zero σ).symm))
  have hy_min : ∀ n : ℤ, n ≠ 0 → ∀ j ∈ ((wittBasis k).repr (σ (W n))).support, M₀ ≤ j := by
    intro n _
    have hyn := Finsupp.support_nonempty_iff.mpr (hσ_W_ne n)
    let N₀ := ((wittBasis k).repr (σ (W n))).support.min' hyn
    have hN₀_mem := Finset.min'_mem _ hyn
    have hN₀_le : ∀ j ∈ ((wittBasis k).repr (σ (W n))).support, N₀ ≤ j :=
      fun j hj ↦ Finset.min'_le _ j hj
    have hbr : ⁅σ (W 0), σ (W n)⁆ = (n : k) • σ (W n) := by
      rw [← LieEquiv.map_lie, wittBracket_W, zero_add, sub_zero, map_smul]
    have hcoeff := congrArg (fun z : WittAlgebra k ↦ (wittBasis k).repr z (M₀ + N₀)) hbr
    rw [lie_coeff_extreme (fun i hi j hj _ ↦ by
        have := hM₀_le i hi; have := hN₀_le j hj; omega),
      map_smul, Finsupp.smul_apply, smul_eq_mul] at hcoeff
    have hy0 : (wittBasis k).repr (σ (W n)) (M₀ + N₀) = 0 :=
      Finsupp.notMem_support_iff.mp fun hmem ↦ by have := hN₀_le _ hmem; omega
    rw [hy0, mul_zero] at hcoeff
    have hcast : ((N₀ - M₀ : ℤ) : k) = 0 := (mul_eq_zero.mp hcoeff).resolve_right
      (mul_ne_zero (Finsupp.mem_support_iff.mp hM₀_mem) (Finsupp.mem_support_iff.mp hN₀_mem))
    have hNM : N₀ = M₀ := by have : (N₀ - M₀ : ℤ) = 0 := Int.cast_eq_zero.mp hcast; omega
    intro j hj; rw [← hNM]; exact hN₀_le j hj
  have hvanish : ∀ n : ℤ, (wittBasis k).repr (σ (W n)) (M₀ - 1) = 0 := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; exact Finsupp.notMem_support_iff.mp fun hmem ↦ by have := hM₀_le _ hmem; omega
    · exact Finsupp.notMem_support_iff.mp fun hmem ↦ by have := hy_min n hn _ hmem; omega
  obtain ⟨u, hu⟩ := σ.surjective (W (M₀ - 1))
  change σ u = W (M₀ - 1) at hu
  have h0 : (wittBasis k).repr (σ u) (M₀ - 1) = 0 := by
    have hσ_map_W : σ u = ((wittBasis k).repr u).sum fun n a ↦ a • σ (W n) := by
      conv_lhs => rw [witt_eq_sum_W u]
      rw [map_finsuppSum]
      exact Finsupp.sum_congr fun n _ ↦ map_smul σ ((wittBasis k).repr u n) (W n)
    rw [hσ_map_W, map_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
    exact Finset.sum_eq_zero fun n _ ↦ by
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hvanish n, mul_zero]
  rw [congrArg (wittBasis k).repr hu, wittBasis_repr_W, Finsupp.single_eq_same] at h0
  exact one_ne_zero h0

private lemma witt_auto_diag_case {k : Type*} [Field k] [CharZero k]
    (σ : WittAlgebra k ≃ₗ⁅k⁆ WittAlgebra k)
    (hdiag : ∀ n : ℤ, ((wittBasis k).repr (σ (W n))).support ⊆ {n}) :
    ∃ a : kˣ, ∀ n : ℤ, σ (W n) = (a : k) ^ n • W n := by
  let f : ℤ → k := fun n ↦ (wittBasis k).repr (σ (W n)) n
  have hσ_single : ∀ n : ℤ, σ (W n) = f n • W n := fun n ↦ by
    apply (wittBasis k).repr.injective; ext j
    rw [map_smul, wittBasis_repr_W, Finsupp.smul_single, smul_eq_mul, mul_one]
    by_cases hj : j = n
    · subst hj; simp [f]
    · rw [Finsupp.single_eq_of_ne hj]
      exact Finsupp.notMem_support_iff.mp fun hmem ↦ hj (Finset.mem_singleton.mp (hdiag n hmem))
  have hf_ne : ∀ n : ℤ, f n ≠ 0 := fun n hf ↦ by
    have h0 : σ (W n) = 0 := by rw [hσ_single n, hf, zero_smul]
    exact W_ne_zero n (σ.injective (h0.trans (map_zero σ).symm))
  have hmul : ∀ m n : ℤ, m ≠ n → f (m + n) = f m * f n := by
    intro m n hmn
    have hbr := LieEquiv.map_lie σ (W m) (W n)
    rw [wittBracket_W, map_smul, hσ_single m, hσ_single n, hσ_single (m + n),
      smul_lie, lie_smul, wittBracket_W, smul_smul, smul_smul] at hbr
    have hcoeff := congrArg (fun z : WittAlgebra k ↦ (wittBasis k).repr z (m + n)) hbr
    simp only [map_smul, wittBasis_repr_W, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finsupp.single_eq_same] at hcoeff
    exact mul_left_cancel₀ (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmn.symm))
      (hcoeff.trans (by ring))
  obtain ⟨a, ha⟩ := exists_zpow_of_mul_eq f hf_ne hmul
  exact ⟨a, fun n ↦ (hσ_single n).trans (congrArg (· • W n) (ha n))⟩

/-- Classification of `k`-Lie algebra automorphisms of `WittAlgebra k` over any characteristic-zero
field `k`: every `σ : WittAlgebra k ≃ₗ⁅k⁆ WittAlgebra k` is either `W_n ↦ a^n • W_n` or
`W_n ↦ -(a^n) • W_{-n}` for some `a ∈ kˣ`. -/
theorem witt_lieEquiv_classification {k : Type*} [Field k] [CharZero k]
    (σ : WittAlgebra k ≃ₗ⁅k⁆ WittAlgebra k) :
    ∃ a : kˣ,
      (∀ n : ℤ, σ (W n) = (a : k) ^ n • W n) ∨
        (∀ n : ℤ, σ (W n) = -((a : k) ^ n) • W (-n)) := by
  let τ₀ : WittAlgebra k ≃ₗ⁅k⁆ WittAlgebra k := wittNegFlipLieEquiv (1 : kˣ)
  have hσ_W_ne : ∀ n : ℤ, (wittBasis k).repr (σ (W n)) ≠ 0 := fun n h ↦
    W_ne_zero n (σ.injective (((wittBasis k).repr.injective (by simpa using h)).trans
      (map_zero σ).symm))
  have hsupp_zero : ((wittBasis k).repr (σ (W 0))).support ⊆ {0} := by
    intro m hm; rw [Finset.mem_singleton]
    have hpos : 0 ≤ m := witt_auto_W_zero_support_nonneg σ m hm
    have hneg_mem : -m ∈ ((wittBasis k).repr ((σ.trans τ₀) (W 0))).support := by
      rw [Finsupp.mem_support_iff, LieEquiv.trans_apply, wittNegFlip_one_repr, neg_neg]
      exact neg_ne_zero.mpr (Finsupp.mem_support_iff.mp hm)
    have hneg : 0 ≤ -m := witt_auto_W_zero_support_nonneg (σ.trans τ₀) (-m) hneg_mem
    omega
  let c : k := (wittBasis k).repr (σ (W 0)) 0
  have hσ0 : σ (W 0) = c • W 0 := by
    apply (wittBasis k).repr.injective; ext j
    rw [map_smul, wittBasis_repr_W, Finsupp.smul_single, smul_eq_mul, mul_one]
    by_cases hj : j = 0
    · subst hj; simp [c]
    · rw [Finsupp.single_eq_of_ne hj]
      exact Finsupp.notMem_support_iff.mp fun hmem ↦ hj (Finset.mem_singleton.mp (hsupp_zero hmem))
  have hweight : ∀ n j : ℤ, j ∈ ((wittBasis k).repr (σ (W n))).support → c * (j : k) = (n : k) :=
    fun n j hj ↦ by
      have hbr : ⁅σ (W 0), σ (W n)⁆ = (n : k) • σ (W n) := by
        rw [← LieEquiv.map_lie, wittBracket_W, zero_add, sub_zero, map_smul]
      rw [hσ0, smul_lie] at hbr
      have hcoeff := congrArg (fun z : WittAlgebra k ↦ (wittBasis k).repr z j) hbr
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, lie_W_zero_repr,
        map_smul, Finsupp.smul_apply, smul_eq_mul] at hcoeff
      exact mul_right_cancel₀ (Finsupp.mem_support_iff.mp hj) (by rw [mul_assoc, hcoeff])
  obtain ⟨k₁, hk₁⟩ := Finsupp.support_nonempty_iff.mpr (hσ_W_ne 1)
  have hck₁ : c * (k₁ : k) = 1 := by simpa using hweight 1 k₁ hk₁
  have hsupp_n : ∀ n : ℤ, ((wittBasis k).repr (σ (W n))).support ⊆ {n * k₁} := by
    intro n j hj; rw [Finset.mem_singleton]
    have hcast : (j : k) = ((n * k₁ : ℤ) : k) := by
      calc (j : k) = 1 * (j : k) := (one_mul _).symm
        _ = (k₁ : k) * (c * (j : k)) := by rw [← hck₁]; ring
        _ = (k₁ : k) * (n : k) := by rw [hweight n j hj]
        _ = ((n * k₁ : ℤ) : k) := by push_cast; ring
    exact Int.cast_inj.mp hcast
  have hk₁_unit : k₁ = 1 ∨ k₁ = -1 := by
    obtain ⟨u, hu⟩ := σ.surjective (W 1)
    change σ u = W 1 at hu
    have hσ_map_W : σ u = ((wittBasis k).repr u).sum fun n a ↦ a • σ (W n) := by
      conv_lhs => rw [witt_eq_sum_W u]
      rw [map_finsuppSum]
      exact Finsupp.sum_congr fun n _ ↦ map_smul σ ((wittBasis k).repr u n) (W n)
    have hcoeff1 : (wittBasis k).repr (σ u) 1 = 1 := by
      rw [congrArg (wittBasis k).repr hu, wittBasis_repr_W, Finsupp.single_eq_same]
    rw [hσ_map_W, map_finsuppSum, Finsupp.sum_apply, Finsupp.sum] at hcoeff1
    have hex : ∃ n ∈ ((wittBasis k).repr u).support,
        (wittBasis k).repr ((wittBasis k).repr u n • σ (W n)) 1 ≠ 0 := by
      by_contra hcon; push Not at hcon
      rw [Finset.sum_eq_zero hcon] at hcoeff1; exact zero_ne_one hcoeff1
    obtain ⟨n, _, hn⟩ := hex
    have hσ_single : σ (W n) = (wittBasis k).repr (σ (W n)) (n * k₁) • W (n * k₁) := by
      apply (wittBasis k).repr.injective; ext j
      rw [map_smul, wittBasis_repr_W, Finsupp.smul_single, smul_eq_mul, mul_one]
      by_cases hj : j = n * k₁
      · subst hj; simp
      · rw [Finsupp.single_eq_of_ne hj]
        exact Finsupp.notMem_support_iff.mp fun hmem ↦
          hj (Finset.mem_singleton.mp (hsupp_n n hmem))
    rw [hσ_single, smul_smul, map_smul, wittBasis_repr_W, Finsupp.smul_single,
      smul_eq_mul, mul_one] at hn
    have hnk₁ : n * k₁ = 1 := by
      by_contra hne; exact hn (Finsupp.single_eq_of_ne (Ne.symm hne))
    exact Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm n k₁ ▸ hnk₁)
  rcases hk₁_unit with rfl | rfl
  · obtain ⟨a, ha⟩ := witt_auto_diag_case σ (by simpa using hsupp_n)
    exact ⟨a, Or.inl ha⟩
  · have hτ_diag : ∀ n : ℤ, ((wittBasis k).repr ((σ.trans τ₀) (W n))).support ⊆ {n} := by
      intro n j hj; rw [Finset.mem_singleton]
      have hj' : -j ∈ ((wittBasis k).repr (σ (W n))).support := by
        rw [Finsupp.mem_support_iff, LieEquiv.trans_apply, wittNegFlip_one_repr] at hj
        exact Finsupp.mem_support_iff.mpr (neg_ne_zero.mp hj)
      have hneg := Finset.mem_singleton.mp (hsupp_n n hj')
      omega
    obtain ⟨a, ha⟩ := witt_auto_diag_case (σ.trans τ₀) hτ_diag
    refine ⟨a, Or.inr fun n ↦ ?_⟩
    have hstep := congrArg τ₀ (ha n)
    rw [LieEquiv.trans_apply] at hstep
    have hinv : τ₀ (τ₀ (σ (W n))) = σ (W n) := τ₀.left_inv (σ (W n))
    rw [hinv, map_smul] at hstep
    simpa [τ₀, smul_neg] using hstep

end Classification

end Automorphisms

end Papers.arxiv_2607_08389
