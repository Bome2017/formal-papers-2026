module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Durea, Elena-Cristina Stamate,
   "Dually cone-boundedness of a set and applications", arXiv:2601.07517,
   https://arxiv.org/abs/2601.07517. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ReflexiveCone
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Analysis.Convex.Recession.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Core Definitions and Section 1–2 Preliminaries for Dually Cone-Bounded Sets

This module defines the fundamental notions of Marius Durea and Elena-Cristina Stamate,
*"Dually cone-boundedness of a set and applications"* (`arXiv:2601.07517v1`), using canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers, and establishes the Section 1–2 cone duality,
Minkowski-closure, weak-star bipolar, barrier–recession duality, and support-infimum preliminaries.

## Main declarations

- `negDualCone`, `predualCone`, `negPredualCone`, `dualConeOfSet`, `bipolarDualCone`,
  `weakStarClosure`, `IsWeakStarClosed`.
- `tilde`, `IsConeBounded`, `IsDuallyConeBounded`, `mFun`, `excess`, `barrierCone`,
  `IsHyperbolic`, `IsPseudoHyperbolic`.
- `IsParetoMin`, `IsWeakParetoMin`, `HasDuallyConeMinimality`, `IsConeConvex`.
- Section 1 identities: `closure_add_closure_left`, `closure_add_closure`, `tilde_add_cone`,
  `tilde_add_tilde`, `bipolar_convexCone`, `weakStarBipolar_eq_weakStarClosure`,
  `weakStarBipolar_of_isWeakStarClosed`, `recessionCone_eq_iInter_smul_sub`,
  `negPredualCone_barrierCone`, `weakStarClosure_barrierCone`.
- Basic API for `mFun`: `mFun_tilde`, `mFun_add`, `mFun_smul_nonneg`, `mFun_add_le`,
  `upperSemicontinuous_mFun`.

## Source correspondence

- Section 1 (`Durea_Stamate_db_arxiv.tex:145-209`): dual/predual cones, bipolar theorems,
  `\tilde{A} = \mathrm{cl}\,\mathrm{conv}(A + K)`, and `\tilde{A} + K = \tilde{A}`,
  `\widetilde{A + B} = \mathrm{cl}(\tilde{A} + \tilde{B})`.
- Section 2 (`Durea_Stamate_db_arxiv.tex:273-628`): `IsConeBounded`, `IsDuallyConeBounded`,
  `mFun`, `excess`, `barrierCone`, `IsHyperbolic`, `IsPseudoHyperbolic`, and barrier–recession
  identities.
- Section 4.1 (`Durea_Stamate_db_arxiv.tex:1131-1165`): `IsParetoMin`, `IsWeakParetoMin`,
  `HasDuallyConeMinimality`, `IsConeConvex`.

## Formalization Notes

None in the declarations of this module.
-/

@[expose] public section

namespace Papers.arxiv_2601_07517

open Filter Set Topology
open scoped Pointwise ENNReal

section ConesAndBipolar

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The negative strong dual cone `K⁻ = -K⁺ = {x* ∈ X* | ∀ x ∈ K, x* x ≤ 0}`. -/
def negDualCone (K : ProperCone ℝ X) : ProperCone ℝ (StrongDual ℝ X) where
  carrier := {f : StrongDual ℝ X | ∀ ⦃x : X⦄, x ∈ K → f x ≤ 0}
  zero_mem' _ _ := le_rfl
  add_mem' {f g} hf hg x hx := add_nonpos (hf hx) (hg hx)
  smul_mem' c {f} hf x hx := mul_nonpos_of_nonneg_of_nonpos c.2 (hf hx)
  isClosed' := by
    rw [show {f : StrongDual ℝ X | ∀ ⦃x : X⦄, x ∈ K → f x ≤ 0} =
      ⋂ x : ↥(K : Set X), {f : StrongDual ℝ X | f x.1 ≤ 0} by ext; simp]
    exact isClosed_iInter fun x ↦
      isClosed_Iic.preimage (ContinuousLinearMap.apply ℝ ℝ x.1).continuous

/-- Definitional carrier equality for `negDualCone`. -/
lemma negDualCone_def (K : ProperCone ℝ X) :
    (negDualCone K : Set (StrongDual ℝ X)) = {f : StrongDual ℝ X | ∀ ⦃x : X⦄, x ∈ K → f x ≤ 0} :=
  rfl

/-- Membership characterization for `negDualCone`. -/
@[simp, grind =] lemma mem_negDualCone {K : ProperCone ℝ X} {f : StrongDual ℝ X} :
    f ∈ negDualCone K ↔ ∀ ⦃x : X⦄, x ∈ K → f x ≤ 0 := .rfl

/-- `f ∈ negDualCone K` if and only if `-f ∈ K.strongDual`. -/
lemma mem_negDualCone_iff_neg_mem_strongDual {K : ProperCone ℝ X} {f : StrongDual ℝ X} :
    f ∈ negDualCone K ↔ -f ∈ K.strongDual := by
  simp [ProperCone.mem_strongDual]

/-- The negative strong dual cone equals the negation of `K.strongDual`. -/
lemma coe_negDualCone_eq_neg (K : ProperCone ℝ X) :
    (negDualCone K : Set (StrongDual ℝ X)) = -(K.strongDual : Set (StrongDual ℝ X)) := by
  ext f
  simp

/-- The positive predual cone `E⁺ = {x ∈ X | ∀ f ∈ E, 0 ≤ f x}` of a subset `E ⊆ X*`. -/
def predualCone (E : Set (StrongDual ℝ X)) : ProperCone ℝ X where
  carrier := {x : X | ∀ ⦃f : StrongDual ℝ X⦄, f ∈ E → 0 ≤ f x}
  zero_mem' _ _ := by simp
  add_mem' {x y} hx hy f hf := by rw [map_add]; exact add_nonneg (hx hf) (hy hf)
  smul_mem' c {x} hx f hf := by
    change 0 ≤ f ((c : ℝ) • x)
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg c.2 (hx hf)
  isClosed' := by
    rw [show {x : X | ∀ ⦃f : StrongDual ℝ X⦄, f ∈ E → 0 ≤ f x} =
      ⋂ f : ↥E, {x : X | 0 ≤ f.1 x} by ext; simp]
    exact isClosed_iInter fun f ↦ isClosed_Ici.preimage f.1.continuous

/-- Definitional carrier equality for `predualCone`. -/
lemma predualCone_def (E : Set (StrongDual ℝ X)) :
    (predualCone E : Set X) = {x : X | ∀ ⦃f : StrongDual ℝ X⦄, f ∈ E → 0 ≤ f x} := rfl

/-- Membership characterization for `predualCone`. -/
@[simp, grind =] lemma mem_predualCone {E : Set (StrongDual ℝ X)} {x : X} :
    x ∈ predualCone E ↔ ∀ ⦃f : StrongDual ℝ X⦄, f ∈ E → 0 ≤ f x := .rfl

/-- For a `ProperCone` `L` in `StrongDual ℝ X`, `predualCone (L : Set _)` equals `L.predual`. -/
lemma predualCone_coe_properCone (L : ProperCone ℝ (StrongDual ℝ X)) :
    predualCone (L : Set (StrongDual ℝ X)) = L.predual := rfl

/-- The negative predual cone `E⁻ = -E⁺ = {x ∈ X | ∀ f ∈ E, f x ≤ 0}`. -/
def negPredualCone (E : Set (StrongDual ℝ X)) : ProperCone ℝ X where
  carrier := {x : X | ∀ ⦃f : StrongDual ℝ X⦄, f ∈ E → f x ≤ 0}
  zero_mem' _ _ := by simp
  add_mem' {x y} hx hy f hf := by rw [map_add]; exact add_nonpos (hx hf) (hy hf)
  smul_mem' c {x} hx f hf := by
    change f ((c : ℝ) • x) ≤ 0
    rw [map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos c.2 (hx hf)
  isClosed' := by
    rw [show {x : X | ∀ ⦃f : StrongDual ℝ X⦄, f ∈ E → f x ≤ 0} =
      ⋂ f : ↥E, {x : X | f.1 x ≤ 0} by ext; simp]
    exact isClosed_iInter fun f ↦ isClosed_Iic.preimage f.1.continuous

/-- Definitional carrier equality for `negPredualCone`. -/
lemma negPredualCone_def (E : Set (StrongDual ℝ X)) :
    (negPredualCone E : Set X) = {x : X | ∀ ⦃f : StrongDual ℝ X⦄, f ∈ E → f x ≤ 0} := rfl

/-- Membership characterization for `negPredualCone`. -/
@[simp, grind =] lemma mem_negPredualCone {E : Set (StrongDual ℝ X)} {x : X} :
    x ∈ negPredualCone E ↔ ∀ ⦃f : StrongDual ℝ X⦄, f ∈ E → f x ≤ 0 := .rfl

/-- `x ∈ negPredualCone E` if and only if `-x ∈ predualCone E`. -/
lemma mem_negPredualCone_iff_neg_mem_predualCone {E : Set (StrongDual ℝ X)} {x : X} :
    x ∈ negPredualCone E ↔ -x ∈ predualCone E := by
  simp

/-- The negative predual cone equals the negation of `predualCone E`. -/
lemma coe_negPredualCone_eq_neg (E : Set (StrongDual ℝ X)) :
    (negPredualCone E : Set X) = -(predualCone E : Set X) := by
  ext x
  simp

/-- Positive polar cone `Q⁺ = {f ∈ X* | ∀ x ∈ Q, 0 ≤ f x}` of an arbitrary subset `Q ⊆ X`. -/
def dualConeOfSet (Q : Set X) : ProperCone ℝ (StrongDual ℝ X) where
  carrier := {f : StrongDual ℝ X | ∀ ⦃x : X⦄, x ∈ Q → 0 ≤ f x}
  zero_mem' _ _ := le_rfl
  add_mem' {f g} hf hg x hx := add_nonneg (hf hx) (hg hx)
  smul_mem' c {f} hf x hx := mul_nonneg c.2 (hf hx)
  isClosed' := by
    rw [show {f : StrongDual ℝ X | ∀ ⦃x : X⦄, x ∈ Q → 0 ≤ f x} =
      ⋂ x : ↥Q, {f : StrongDual ℝ X | 0 ≤ f x.1} by ext; simp]
    exact isClosed_iInter fun x ↦
      isClosed_Ici.preimage (ContinuousLinearMap.apply ℝ ℝ x.1).continuous

/-- Membership characterization for `dualConeOfSet`. -/
@[simp, grind =] lemma mem_dualConeOfSet {Q : Set X} {f : StrongDual ℝ X} :
    f ∈ dualConeOfSet Q ↔ ∀ ⦃x : X⦄, x ∈ Q → 0 ≤ f x := .rfl

/-- The polar of a set `Q` equals the polar of its closure. -/
@[simp] lemma dualConeOfSet_closure (Q : Set X) :
    dualConeOfSet (closure Q) = dualConeOfSet Q := by
  ext f
  refine ⟨fun hf x hx ↦ hf (subset_closure hx), fun hf x hx ↦ ?_⟩
  exact closure_minimal hf (isClosed_Ici.preimage f.continuous) hx

/-- **Primal cone bipolar theorem**: for a nonempty convex cone `Q ⊆ X`, `Q⁺⁺ = closure Q`. -/
theorem bipolar_convexCone (Q : ConvexCone ℝ X) (hQ : (Q : Set X).Nonempty) :
    (predualCone (dualConeOfSet (Q : Set X) : Set (StrongDual ℝ X)) : Set X) =
      closure (Q : Set X) := by
  have h0 : (0 : X) ∈ closure (Q : Set X) := by
    obtain ⟨x₀, hx₀⟩ := hQ
    have hmem : ∀ n : ℕ, ((1 / ((n : ℝ) + 1) : ℝ)) • x₀ ∈ (Q : Set X) :=
      fun n ↦ Q.smul_mem (by positivity) hx₀
    have htend : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ)) • x₀) atTop (𝓝 (0 : X)) := by
      simpa [one_div, zero_smul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul (tendsto_const_nhds (x := x₀))
    exact isClosed_closure.mem_of_tendsto htend
      (Eventually.of_forall fun n ↦ subset_closure (hmem n))
  let Qcl : ProperCone ℝ X :=
    { carrier := closure (Q : Set X)
      zero_mem' := h0
      add_mem' := fun hx hy ↦ Q.closure.add_mem hx hy
      smul_mem' := fun c _ hx ↦ by
        rcases eq_or_lt_of_le c.2 with hc0 | hcpos
        · have hce : (c : ℝ) = 0 := hc0.symm
          change (c : ℝ) • _ ∈ closure (Q : Set X)
          rw [hce, zero_smul]
          exact h0
        · exact Q.closure.smul_mem hcpos hx
      isClosed' := isClosed_closure }
  have hdual : dualConeOfSet (Q : Set X) = Qcl.strongDual := by
    ext f
    rw [ProperCone.mem_strongDual]
    change f ∈ dualConeOfSet (Q : Set X) ↔ ∀ ⦃x : X⦄, x ∈ closure (Q : Set X) → 0 ≤ f x
    rw [← mem_dualConeOfSet, dualConeOfSet_closure (Q : Set X), mem_dualConeOfSet]
  rw [hdual, predualCone_coe_properCone, ProperCone.predual_strongDual_eq]
  rfl

/-- Weak-star closure of a subset `E ⊆ StrongDual ℝ X`. -/
noncomputable def weakStarClosure (E : Set (StrongDual ℝ X)) : Set (StrongDual ℝ X) :=
  StrongDual.toWeakDual ⁻¹' closure (StrongDual.toWeakDual '' E)

/-- Definitional equality for `weakStarClosure`. -/
lemma weakStarClosure_def (E : Set (StrongDual ℝ X)) :
    weakStarClosure E = StrongDual.toWeakDual ⁻¹' closure (StrongDual.toWeakDual '' E) := rfl

/-- Predicate expressing that `E ⊆ StrongDual ℝ X` is closed in the weak-star topology. -/
def IsWeakStarClosed (E : Set (StrongDual ℝ X)) : Prop :=
  IsClosed (StrongDual.toWeakDual '' E)

/-- Definitional equality for `IsWeakStarClosed`. -/
lemma isWeakStarClosed_def (E : Set (StrongDual ℝ X)) :
    IsWeakStarClosed E = IsClosed (StrongDual.toWeakDual '' E) := rfl

/-- Characterization of `IsWeakStarClosed`: `weakStarClosure E = E`. -/
lemma isWeakStarClosed_iff_weakStarClosure_eq {E : Set (StrongDual ℝ X)} :
    IsWeakStarClosed E ↔ weakStarClosure E = E := by
  rw [isWeakStarClosed_def, weakStarClosure_def]
  constructor
  · intro hcl
    rw [hcl.closure_eq, Set.preimage_image_eq _ StrongDual.toWeakDual.injective]
  · intro heq
    have hcl : closure (StrongDual.toWeakDual '' E) = StrongDual.toWeakDual '' E := by
      rw [← Set.image_preimage_eq (closure (StrongDual.toWeakDual '' E))
        StrongDual.toWeakDual.surjective, heq]
    rw [← hcl]
    exact isClosed_closure

/-- Weak-star bipolar of `E ⊆ X*`: `E⁺⁺ = (predualCone E)⁺`. -/
def bipolarDualCone (E : Set (StrongDual ℝ X)) : ProperCone ℝ (StrongDual ℝ X) :=
  (predualCone E).strongDual

/-- Membership characterization for `bipolarDualCone`. -/
@[simp, grind =] lemma mem_bipolarDualCone {E : Set (StrongDual ℝ X)} {f : StrongDual ℝ X} :
    f ∈ bipolarDualCone E ↔ ∀ ⦃x : X⦄, x ∈ predualCone E → 0 ≤ f x := by
  simp [bipolarDualCone]

/-- Every set `E ⊆ X*` is contained in its bipolar `bipolarDualCone E`. -/
lemma subset_bipolarDualCone (E : Set (StrongDual ℝ X)) :
    E ⊆ (bipolarDualCone E : Set (StrongDual ℝ X)) :=
  fun _ hf _ hx ↦ hx hf

/-- `bipolarDualCone E` is closed in the weak-star topology. -/
lemma isWeakStarClosed_bipolarDualCone (E : Set (StrongDual ℝ X)) :
    IsWeakStarClosed (bipolarDualCone E : Set (StrongDual ℝ X)) := by
  rw [isWeakStarClosed_def]
  have himg : StrongDual.toWeakDual '' (bipolarDualCone E : Set (StrongDual ℝ X)) =
      ⋂ x : ↥(predualCone E : Set X), {w : WeakDual ℝ X | 0 ≤ w x.1} := by
    ext w
    simp only [Set.mem_image, SetLike.mem_coe, mem_bipolarDualCone, Set.mem_iInter,
      Set.mem_ofPred_eq, Subtype.forall]
    constructor
    · rintro ⟨f, hf, rfl⟩ x hx
      exact hf hx
    · intro hw
      refine ⟨w.toStrongDual, fun x hx ↦ hw x hx, rfl⟩
  rw [himg]
  exact isClosed_iInter fun x ↦ isClosed_Ici.preimage (WeakDual.eval_continuous x.1)

/-- **Weak-star cone bipolar theorem**: for any pointed cone `E ⊆ StrongDual ℝ X`,
`E⁺⁺ = cl_{w*}(E)`. -/
theorem weakStarBipolar_eq_weakStarClosure (E : PointedCone ℝ (StrongDual ℝ X)) :
    (bipolarDualCone (E : Set (StrongDual ℝ X)) : Set (StrongDual ℝ X)) =
      weakStarClosure (E : Set (StrongDual ℝ X)) := by
  let : LocallyConvexSpace ℝ (WeakDual ℝ X) := (WeakDual.withSeminorms ℝ X).toLocallyConvexSpace
  refine Set.Subset.antisymm ?_ ?_
  · intro f hf
    by_contra hnf
    let Ew : PointedCone ℝ (WeakDual ℝ X) := E.map StrongDual.toWeakDual.toLinearMap
    let Cw : ProperCone ℝ (WeakDual ℝ X) :=
      { toSubmodule := Ew.closure
        isClosed' := isClosed_closure }
    have hCw_coe :
        (Cw : Set (WeakDual ℝ X)) = closure (StrongDual.toWeakDual '' (E : Set _)) :=
      rfl
    have hfnot : StrongDual.toWeakDual f ∉ Cw := by
      change StrongDual.toWeakDual f ∉ (Cw : Set (WeakDual ℝ X))
      rw [hCw_coe]
      simpa [weakStarClosure_def] using hnf
    obtain ⟨Φ, hΦCw, hΦf⟩ := Cw.hyperplane_separation_point hfnot
    obtain ⟨x, hx⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ X) Φ
    have hxΦ : ∀ g : StrongDual ℝ X, Φ (StrongDual.toWeakDual g) = g x := fun g ↦ by
      have h := DFunLike.congr_fun hx (StrongDual.toWeakDual g)
      exact h.symm
    have hxpre : x ∈ predualCone (E : Set (StrongDual ℝ X)) := by
      intro g hg
      rw [← hxΦ g]
      exact hΦCw (StrongDual.toWeakDual g) (subset_closure ⟨g, hg, rfl⟩)
    have hfx : 0 ≤ f x := hf hxpre
    rw [← hxΦ f] at hfx
    exact hΦf.not_ge hfx
  · have hwcl := isWeakStarClosed_bipolarDualCone (E : Set (StrongDual ℝ X))
    rw [isWeakStarClosed_def] at hwcl
    have hsub : closure (StrongDual.toWeakDual '' (E : Set (StrongDual ℝ X))) ⊆
        StrongDual.toWeakDual '' (bipolarDualCone (E : Set (StrongDual ℝ X)) : Set _) :=
      closure_minimal (Set.image_mono (subset_bipolarDualCone (E : Set (StrongDual ℝ X)))) hwcl
    intro f hf
    rcases hsub hf with ⟨g, hg, hgf⟩
    exact (StrongDual.toWeakDual.injective hgf) ▸ hg

/-- A weak-star closed convex cone `E ⊆ StrongDual ℝ X` equals its own bipolar `E⁺⁺`. -/
theorem weakStarBipolar_of_isWeakStarClosed (E : PointedCone ℝ (StrongDual ℝ X))
    (hE : IsWeakStarClosed (E : Set (StrongDual ℝ X))) :
    (bipolarDualCone (E : Set (StrongDual ℝ X)) : Set (StrongDual ℝ X)) =
      (E : Set (StrongDual ℝ X)) := by
  rw [weakStarBipolar_eq_weakStarClosure, isWeakStarClosed_iff_weakStarClosure_eq.mp hE]

end ConesAndBipolar

section ClosureAdd

variable {X : Type*} [NormedAddCommGroup X]

/-- Topological closure of the sum of two sets equals the closure of the sum with one set closed. -/
lemma closure_add_closure_left (M N : Set X) :
    closure (closure M + N) = closure (M + N) := by
  refine Subset.antisymm (closure_minimal ?_ isClosed_closure)
    (closure_mono (add_subset_add subset_closure Subset.rfl))
  rintro _ ⟨m, hm, n, hn, rfl⟩
  exact mem_closure_iff_nhds.mpr fun U hU ↦ by
    have hpre : (· + n) ⁻¹' U ∈ 𝓝 m :=
      (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds hU
    obtain ⟨m', hm', hm'U⟩ := mem_closure_iff_nhds.mp hm _ hpre
    exact ⟨m' + n, hm', m', hm'U, n, hn, rfl⟩

/-- Symmetric closure-sum identity `cl(M + cl N) = cl(M + N)`. -/
private lemma closure_add_closure_right (M N : Set X) :
    closure (M + closure N) = closure (M + N) := by
  rw [add_comm M (closure N), closure_add_closure_left, add_comm]

/-- Closure-sum identity for both summands: `cl(cl M + cl N) = cl(M + N)`. -/
lemma closure_add_closure (M N : Set X) :
    closure (closure M + closure N) = closure (M + N) := by
  rw [closure_add_closure_left, closure_add_closure_right]

end ClosureAdd

section TildeAndBoundedness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The cone-convex-closed hull `\tilde{A} = \mathrm{cl}\,\mathrm{conv}(A + K)`. -/
def tilde (K : ProperCone ℝ X) (A : Set X) : Set X :=
  closure (convexHull ℝ (A + (K : Set X)))

/-- Definitional equality for `tilde`. -/
lemma tilde_def (K : ProperCone ℝ X) (A : Set X) :
    tilde K A = closure (convexHull ℝ (A + (K : Set X))) := rfl

/-- `tilde K A` is closed. -/
lemma isClosed_tilde (K : ProperCone ℝ X) (A : Set X) : IsClosed (tilde K A) :=
  isClosed_closure

/-- `tilde K A` is convex. -/
lemma convex_tilde (K : ProperCone ℝ X) (A : Set X) : Convex ℝ (tilde K A) :=
  (convex_convexHull ℝ _).closure

/-- `A ⊆ tilde K A`. -/
lemma subset_tilde (K : ProperCone ℝ X) (A : Set X) : A ⊆ tilde K A := fun a ha ↦
  subset_closure (subset_convexHull ℝ _ ⟨a, ha, 0, K.zero_mem, add_zero a⟩)

/-- `A + K ⊆ tilde K A`. -/
lemma add_cone_subset_tilde (K : ProperCone ℝ X) (A : Set X) :
    A + (K : Set X) ⊆ tilde K A := fun _ hx ↦
  subset_closure (subset_convexHull ℝ _ hx)

/-- Monotonicity of `tilde K` under inclusion. -/
lemma tilde_mono {K : ProperCone ℝ X} {A B : Set X} (h : A ⊆ B) : tilde K A ⊆ tilde K B :=
  closure_mono (convexHull_mono (add_subset_add_right h))

/-- Nonemptiness equivalence for `tilde K A`. -/
@[simp] lemma tilde_nonempty_iff (K : ProperCone ℝ X) (A : Set X) :
    (tilde K A).Nonempty ↔ A.Nonempty := by
  simp only [tilde_def, closure_nonempty_iff, convexHull_nonempty_iff]
  exact ⟨fun ⟨_, a, ha, _, _, _⟩ ↦ ⟨a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, a, ha, 0, K.zero_mem, add_zero a⟩⟩

private lemma cone_add_cone_eq (K : ProperCone ℝ X) :
    (K : Set X) + (K : Set X) = (K : Set X) :=
  Subset.antisymm (by rintro _ ⟨x, hx, y, hy, rfl⟩; exact K.add_mem hx hy)
    fun x hx ↦ ⟨x, hx, 0, K.zero_mem, add_zero x⟩

/-- `tilde K A + K = tilde K A`. -/
@[simp] lemma tilde_add_cone (K : ProperCone ℝ X) (A : Set X) :
    tilde K A + (K : Set X) = tilde K A := by
  refine Subset.antisymm ?_ fun x hx ↦ ⟨x, hx, 0, K.zero_mem, add_zero x⟩
  have h1 : convexHull ℝ (A + (K : Set X)) + (K : Set X) =
      convexHull ℝ (A + (K : Set X)) := by
    calc
      convexHull ℝ (A + (K : Set X)) + (K : Set X)
          = convexHull ℝ (A + (K : Set X)) + convexHull ℝ (K : Set X) := by
            rw [K.convex.convexHull_eq]
      _ = convexHull ℝ (A + (K : Set X) + (K : Set X)) := (convexHull_add _ _).symm
      _ = convexHull ℝ (A + (K : Set X)) := by rw [add_assoc, cone_add_cone_eq K]
  rw [tilde_def]
  calc
    closure (convexHull ℝ (A + (K : Set X))) + (K : Set X)
        ⊆ closure (closure (convexHull ℝ (A + (K : Set X))) + (K : Set X)) := subset_closure
    _ = closure (convexHull ℝ (A + (K : Set X)) + (K : Set X)) :=
        closure_add_closure_left _ _
    _ = closure (convexHull ℝ (A + (K : Set X))) := by rw [h1]

/-- `tilde K (A + K) = tilde K A`. -/
@[simp] lemma tilde_add_cone_inside (K : ProperCone ℝ X) (A : Set X) :
    tilde K (A + (K : Set X)) = tilde K A := by
  rw [tilde_def, tilde_def, add_assoc, cone_add_cone_eq K]

/-- `tilde K (tilde K A) = tilde K A`. -/
@[simp] lemma tilde_idem (K : ProperCone ℝ X) (A : Set X) :
    tilde K (tilde K A) = tilde K A := by
  rw [tilde_def, tilde_add_cone, (convex_tilde K A).convexHull_eq,
    (isClosed_tilde K A).closure_eq]

/-- `tilde K (A + B) = cl(tilde K A + tilde K B)`. -/
lemma tilde_add_tilde (K : ProperCone ℝ X) (A B : Set X) :
    tilde K (A + B) = closure (tilde K A + tilde K B) := by
  have hK : (K : Set X) + (K : Set X) = (K : Set X) := cone_add_cone_eq K
  rw [tilde_def, tilde_def, tilde_def, closure_add_closure, ← convexHull_add]
  have hset : (A + (K : Set X)) + (B + (K : Set X)) = A + B + (K : Set X) := by
    calc
      (A + (K : Set X)) + (B + (K : Set X))
          = (A + B) + ((K : Set X) + (K : Set X)) := by abel
      _ = A + B + (K : Set X) := by rw [hK]
  rw [hset]

/-- `tilde K {0} = (K : Set X)`. -/
@[simp] lemma tilde_singleton_zero (K : ProperCone ℝ X) :
    tilde K ({0} : Set X) = (K : Set X) := by
  have h0 : ({0} : Set X) + (K : Set X) = (K : Set X) := by ext x; simp
  rw [tilde_def, h0, K.convex.convexHull_eq, K.isClosed.closure_eq]

/-- Positive scalar homogeneity of `tilde`: for `0 < t`, `tilde K (t • A) = t • tilde K A`. -/
lemma tilde_smul_pos (K : ProperCone ℝ X) {t : ℝ} (ht : 0 < t) (A : Set X) :
    tilde K (t • A) = t • tilde K A := by
  have hK : t • (K : Set X) = (K : Set X) := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk, rfl⟩
      exact K.smul_mem hk ht.le
    · intro hx
      exact ⟨t⁻¹ • x, K.smul_mem hx (inv_nonneg.mpr ht.le), smul_inv_smul₀ ht.ne' x⟩
  have hcl : closure (t • convexHull ℝ (A + (K : Set X))) =
      t • closure (convexHull ℝ (A + (K : Set X))) :=
    (Homeomorph.smulOfNeZero t ht.ne').image_closure _ |>.symm
  rw [tilde_def, tilde_def, ← hcl]
  congr 1
  calc
    convexHull ℝ (t • A + (K : Set X))
        = convexHull ℝ (t • A + t • (K : Set X)) := by rw [hK]
    _ = convexHull ℝ (t • (A + (K : Set X))) := by rw [smul_add]
    _ = t • convexHull ℝ (A + (K : Set X)) := convexHull_smul t (A + (K : Set X))

/-- `A` is *cone-bounded* (`K`-bounded) if `∃ ℓ ≥ 0, A ⊆ closedBall 0 ℓ + K`. -/
def IsConeBounded (K : ProperCone ℝ X) (A : Set X) : Prop :=
  ∃ ℓ : ℝ, 0 ≤ ℓ ∧ A ⊆ Metric.closedBall (0 : X) ℓ + (K : Set X)

/-- Definitional equality for `IsConeBounded`. -/
lemma isConeBounded_def (K : ProperCone ℝ X) (A : Set X) :
    IsConeBounded K A = ∃ ℓ : ℝ, 0 ≤ ℓ ∧ A ⊆ Metric.closedBall (0 : X) ℓ + (K : Set X) := rfl

/-- Characterization of `IsConeBounded`. -/
@[simp, grind =] lemma isConeBounded_iff {K : ProperCone ℝ X} {A : Set X} :
    IsConeBounded K A ↔ ∃ ℓ : ℝ, 0 ≤ ℓ ∧ A ⊆ Metric.closedBall (0 : X) ℓ + (K : Set X) := .rfl

/-- `A` is *dually cone-bounded* (dually `K`-bounded) if `x*(A)` is bounded below for every
`x* ∈ K⁺`. -/
def IsDuallyConeBounded (K : ProperCone ℝ X) (A : Set X) : Prop :=
  ∀ xStar : StrongDual ℝ X, xStar ∈ K.strongDual → BddBelow (xStar '' A)

/-- Definitional equality for `IsDuallyConeBounded`. -/
lemma isDuallyConeBounded_def (K : ProperCone ℝ X) (A : Set X) :
    IsDuallyConeBounded K A =
      ∀ xStar : StrongDual ℝ X, xStar ∈ K.strongDual → BddBelow (xStar '' A) := rfl

/-- Characterization of `IsDuallyConeBounded`. -/
@[simp, grind =] lemma isDuallyConeBounded_iff {K : ProperCone ℝ X} {A : Set X} :
    IsDuallyConeBounded K A ↔
      ∀ xStar : StrongDual ℝ X, xStar ∈ K.strongDual → BddBelow (xStar '' A) := .rfl

/-- Monotonicity of `IsConeBounded` under subsets. -/
lemma IsConeBounded.subset {K : ProperCone ℝ X} {A B : Set X}
    (hB : IsConeBounded K B) (hAB : A ⊆ B) : IsConeBounded K A :=
  let ⟨ℓ, hℓ, hsub⟩ := hB
  ⟨ℓ, hℓ, hAB.trans hsub⟩

/-- Monotonicity of `IsDuallyConeBounded` under subsets. -/
lemma IsDuallyConeBounded.subset {K : ProperCone ℝ X} {A B : Set X}
    (hB : IsDuallyConeBounded K B) (hAB : A ⊆ B) : IsDuallyConeBounded K A :=
  fun xStar hxStar ↦ (hB xStar hxStar).mono (Set.image_mono hAB)

/-- Every `K`-bounded set is dually `K`-bounded. -/
lemma IsConeBounded.isDuallyConeBounded {K : ProperCone ℝ X} {A : Set X}
    (hA : IsConeBounded K A) : IsDuallyConeBounded K A := by
  obtain ⟨ℓ, _, hsub⟩ := hA
  intro xStar hxStar
  refine ⟨-(‖xStar‖ * ℓ), ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨u, hu, k, hk, rfl⟩ := hsub ha
  have hu_norm : ‖u‖ ≤ ℓ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have h1 : -(‖xStar‖ * ℓ) ≤ xStar u := by
    have hle := abs_le.mp ((Real.norm_eq_abs _).symm.trans_le (xStar.le_opNorm u))
    have hmul : ‖xStar‖ * ‖u‖ ≤ ‖xStar‖ * ℓ :=
      mul_le_mul_of_nonneg_left hu_norm (norm_nonneg xStar)
    linarith [hle.1]
  have h2 : 0 ≤ xStar k := hxStar hk
  rw [map_add]
  linarith

/-- Adding two cone-bounded sets preserves cone-boundedness. -/
lemma IsConeBounded.add {K : ProperCone ℝ X} {A B : Set X}
    (hA : IsConeBounded K A) (hB : IsConeBounded K B) : IsConeBounded K (A + B) := by
  obtain ⟨ℓ₁, hℓ₁, hsub₁⟩ := hA
  obtain ⟨ℓ₂, hℓ₂, hsub₂⟩ := hB
  refine ⟨ℓ₁ + ℓ₂, add_nonneg hℓ₁ hℓ₂, ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  obtain ⟨u₁, hu₁, k₁, hk₁, heq₁⟩ := hsub₁ ha
  obtain ⟨u₂, hu₂, k₂, hk₂, heq₂⟩ := hsub₂ hb
  refine ⟨u₁ + u₂, ?_, k₁ + k₂, K.add_mem hk₁ hk₂, ?_⟩
  · simp only [Metric.mem_closedBall, dist_zero_right] at hu₁ hu₂ ⊢
    exact (norm_add_le u₁ u₂).trans (add_le_add hu₁ hu₂)
  · rw [← heq₁, ← heq₂]
    exact add_add_add_comm u₁ u₂ k₁ k₂

/-- Adding two dually cone-bounded sets preserves dually cone-boundedness. -/
lemma IsDuallyConeBounded.add {K : ProperCone ℝ X} {A B : Set X}
    (hA : IsDuallyConeBounded K A) (hB : IsDuallyConeBounded K B) :
    IsDuallyConeBounded K (A + B) := by
  intro xStar hxStar
  obtain ⟨m₁, hm₁⟩ := hA xStar hxStar
  obtain ⟨m₂, hm₂⟩ := hB xStar hxStar
  refine ⟨m₁ + m₂, ?_⟩
  rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
  rw [map_add]
  exact add_le_add (hm₁ ⟨a, ha, rfl⟩) (hm₂ ⟨b, hb, rfl⟩)

/-- Scaling a dually cone-bounded set by `t ≥ 0` preserves dually cone-boundedness. -/
lemma IsDuallyConeBounded.smul_nonneg {K : ProperCone ℝ X} {A : Set X}
    (hA : IsDuallyConeBounded K A) {t : ℝ} (ht : 0 ≤ t) : IsDuallyConeBounded K (t • A) := by
  intro xStar hxStar
  obtain ⟨m, hm⟩ := hA xStar hxStar
  refine ⟨t * m, ?_⟩
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  rw [map_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hm ⟨a, ha, rfl⟩) ht

/-- The extended-real support-infimum functional `m_A(x*) = \inf_{a \in A} x*(a)`. -/
noncomputable def mFun (A : Set X) (xStar : StrongDual ℝ X) : EReal :=
  sInf ((fun a : X ↦ (xStar a : EReal)) '' A)

/-- Definitional equality for `mFun`. -/
lemma mFun_def (A : Set X) (xStar : StrongDual ℝ X) :
    mFun A xStar = sInf ((fun a : X ↦ (xStar a : EReal)) '' A) := rfl

/-- For nonempty `A`, `mFun A x* < ⊤`. -/
lemma mFun_ne_top {A : Set X} (hA : A.Nonempty) (xStar : StrongDual ℝ X) :
    mFun A xStar ≠ ⊤ := by
  obtain ⟨a, ha⟩ := hA
  have hle : mFun A xStar ≤ (xStar a : EReal) := sInf_le ⟨a, ha, rfl⟩
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle

/-- Lower bound characterization `(r : EReal) ≤ mFun A x* ↔ ∀ a ∈ A, r ≤ x* a`. -/
lemma coe_le_mFun_iff {A : Set X} {xStar : StrongDual ℝ X} {r : ℝ} :
    (r : EReal) ≤ mFun A xStar ↔ ∀ a ∈ A, r ≤ xStar a := by
  simp only [mFun_def, le_sInf_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, EReal.coe_le_coe_iff]

/-- Pointwise evaluation upper bound: `mFun A x* ≤ x* a` for every `a ∈ A`. -/
lemma mFun_le_apply {A : Set X} {xStar : StrongDual ℝ X} {a : X} (ha : a ∈ A) :
    mFun A xStar ≤ (xStar a : EReal) :=
  sInf_le ⟨a, ha, rfl⟩

/-- `mFun A x* ≠ ⊥` if and only if `x*(A)` is bounded below. -/
lemma mFun_ne_bot_iff_bddBelow {A : Set X} {xStar : StrongDual ℝ X} :
    mFun A xStar ≠ ⊥ ↔ BddBelow (xStar '' A) := by
  constructor
  · intro hne
    rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · simp
    · have hne_top : mFun A xStar ≠ ⊤ := mFun_ne_top ⟨a₀, ha₀⟩ xStar
      have hcoe : ((mFun A xStar).toReal : EReal) = mFun A xStar :=
        EReal.coe_toReal hne_top hne
      refine ⟨(mFun A xStar).toReal, ?_⟩
      rintro _ ⟨a, ha, rfl⟩
      exact coe_le_mFun_iff.mp hcoe.le a ha
  · rintro ⟨r, hr⟩
    have hle : (r : EReal) ≤ mFun A xStar :=
      coe_le_mFun_iff.mpr fun a ha ↦ hr ⟨a, ha, rfl⟩
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot r) hle

/-- `A` is dually `K`-bounded iff `mFun A x* ≠ ⊥` for all `x* ∈ K⁺`. -/
lemma isDuallyConeBounded_iff_forall_mFun_ne_bot (K : ProperCone ℝ X) (A : Set X) :
    IsDuallyConeBounded K A ↔ ∀ xStar ∈ K.strongDual, mFun A xStar ≠ ⊥ := by
  simp only [isDuallyConeBounded_iff, mFun_ne_bot_iff_bddBelow]

/-- When `A` is nonempty and `x*(A)` is bounded below, `mFun A x* = (sInf (x* '' A) : EReal)`. -/
lemma mFun_eq_coe_sInf {A : Set X} (hA : A.Nonempty) {xStar : StrongDual ℝ X}
    (hbdd : BddBelow (xStar '' A)) :
    mFun A xStar = ((sInf (xStar '' A) : ℝ) : EReal) := by
  have hne_bot : mFun A xStar ≠ ⊥ := mFun_ne_bot_iff_bddBelow.mpr hbdd
  have hne_top : mFun A xStar ≠ ⊤ := mFun_ne_top hA xStar
  have hcoe : ((mFun A xStar).toReal : EReal) = mFun A xStar := EReal.coe_toReal hne_top hne_bot
  apply le_antisymm
  · rw [← hcoe, EReal.coe_le_coe_iff]
    exact le_csInf (hA.image (⇑xStar))
      (by rintro _ ⟨a, ha, rfl⟩; exact coe_le_mFun_iff.mp hcoe.le a ha)
  · exact coe_le_mFun_iff.mpr fun a ha ↦ csInf_le hbdd ⟨a, ha, rfl⟩

/-- On `x* ∈ K⁺`, `mFun (tilde K A) x* = mFun A x*`. -/
lemma mFun_tilde (K : ProperCone ℝ X) (A : Set X) {xStar : StrongDual ℝ X}
    (hx : xStar ∈ K.strongDual) :
    mFun (tilde K A) xStar = mFun A xStar := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨a, ha, rfl⟩
    exact mFun_le_apply (subset_tilde K A ha)
  · rw [mFun_def (tilde K A) xStar, le_sInf_iff]
    rintro _ ⟨y, hy, rfl⟩
    rcases eq_or_ne (mFun A xStar) ⊥ with hbot | hnbot
    · rw [hbot]; exact bot_le
    · have hbdd : BddBelow (xStar '' A) := mFun_ne_bot_iff_bddBelow.mp hnbot
      rcases A.eq_empty_or_nonempty with rfl | hAne
      · simp [tilde_def] at hy
      · rw [mFun_eq_coe_sInf hAne hbdd, EReal.coe_le_coe_iff]
        set α := sInf (xStar '' A)
        have hsub : A + (K : Set X) ⊆ {z : X | α ≤ xStar z} := by
          rintro _ ⟨a, ha, k, hk, rfl⟩
          rw [Set.mem_ofPred_eq, map_add]
          linarith [csInf_le hbdd ⟨a, ha, rfl⟩, hx hk]
        have hconv : Convex ℝ {z : X | α ≤ xStar z} := by
          intro u hu v hv a b ha hb hab
          rw [Set.mem_ofPred_eq] at hu hv ⊢
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          calc
            α = a * α + b * α := by rw [← add_mul, hab, one_mul]
            _ ≤ a * xStar u + b * xStar v :=
                add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
        have hcl : IsClosed {z : X | α ≤ xStar z} := isClosed_Ici.preimage xStar.continuous
        exact closure_minimal (convexHull_min hsub hconv) hcl hy

/-- For nonempty `A, B`, `mFun (A + B) x* = mFun A x* + mFun B x*`. -/
lemma mFun_add {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) (xStar : StrongDual ℝ X) :
    mFun (A + B) xStar = mFun A xStar + mFun B xStar := by
  apply le_antisymm
  · have hABne : (A + B).Nonempty := hA.add hB
    rcases eq_or_ne (mFun (A + B) xStar) ⊥ with hbot | hnbot
    · rw [hbot]; exact bot_le
    · have hcoe : ((mFun (A + B) xStar).toReal : EReal) = mFun (A + B) xStar :=
        EReal.coe_toReal (mFun_ne_top hABne xStar) hnbot
      set r := (mFun (A + B) xStar).toReal
      have hr : ∀ a ∈ A, ∀ b ∈ B, r ≤ xStar a + xStar b := by
        intro a ha b hb
        simpa only [map_add] using coe_le_mFun_iff.mp hcoe.le (a + b) ⟨a, ha, b, hb, rfl⟩
      have ⟨b₀, hb₀⟩ := hB
      have ⟨a₀, ha₀⟩ := hA
      have hbddA : BddBelow (xStar '' A) :=
        ⟨r - xStar b₀, by rintro _ ⟨a, ha, rfl⟩; linarith [hr a ha b₀ hb₀]⟩
      have hbddB : BddBelow (xStar '' B) :=
        ⟨r - xStar a₀, by rintro _ ⟨b, hb, rfl⟩; linarith [hr a₀ ha₀ b hb]⟩
      rw [mFun_eq_coe_sInf hA hbddA, mFun_eq_coe_sInf hB hbddB, ← EReal.coe_add, ← hcoe,
        EReal.coe_le_coe_iff]
      have hstep : ∀ b ∈ B, r - xStar b ≤ sInf (xStar '' A) := fun b hb ↦
        le_csInf (hA.image (⇑xStar)) (by rintro _ ⟨a, ha, rfl⟩; linarith [hr a ha b hb])
      have hstepB : r - sInf (xStar '' A) ≤ sInf (xStar '' B) :=
        le_csInf (hB.image (⇑xStar)) (by rintro _ ⟨b, hb, rfl⟩; linarith [hstep b hb])
      linarith
  · rw [mFun_def (A + B) xStar, le_sInf_iff]
    rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    change mFun A xStar + mFun B xStar ≤ ((xStar (a + b) : ℝ) : EReal)
    rw [map_add, EReal.coe_add]
    exact add_le_add (mFun_le_apply ha) (mFun_le_apply hb)

/-- Positive homogeneity of `mFun`: for nonempty `A` and `t ≥ 0`,
`mFun (t • A) x* = (t : EReal) * mFun A x*`. -/
lemma mFun_smul_nonneg {A : Set X} (hA : A.Nonempty) {t : ℝ} (ht : 0 ≤ t)
    (xStar : StrongDual ℝ X) :
    mFun (t • A) xStar = (t : EReal) * mFun A xStar := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · have hzero : (0 : ℝ) • A = {0} := by
      ext z
      refine ⟨?_, ?_⟩
      · rintro ⟨a, _, rfl⟩; simp
      · rintro rfl; obtain ⟨a, ha⟩ := hA; exact ⟨a, ha, zero_smul ℝ a⟩
    rw [hzero, EReal.coe_zero, zero_mul, mFun_def]
    simp
  · apply le_antisymm
    · rcases eq_or_ne (mFun (t • A) xStar) ⊥ with hbot | hnbot
      · rw [hbot]; exact bot_le
      · have htAne : (t • A).Nonempty := hA.smul_set
        have hcoe : ((mFun (t • A) xStar).toReal : EReal) = mFun (t • A) xStar :=
          EReal.coe_toReal (mFun_ne_top htAne xStar) hnbot
        set r := (mFun (t • A) xStar).toReal
        have hr : ∀ a ∈ A, r / t ≤ xStar a := fun a ha ↦ by
          have h1 := coe_le_mFun_iff.mp hcoe.le (t • a) ⟨a, ha, rfl⟩
          rw [map_smul, smul_eq_mul] at h1
          exact (div_le_iff₀ hpos).mpr (by linarith)
        have hbddA : BddBelow (xStar '' A) :=
          ⟨r / t, by rintro _ ⟨a, ha, rfl⟩; exact hr a ha⟩
        rw [mFun_eq_coe_sInf hA hbddA, ← EReal.coe_mul, ← hcoe, EReal.coe_le_coe_iff]
        have hle := le_csInf (hA.image (⇑xStar)) (by rintro _ ⟨a, ha, rfl⟩; exact hr a ha)
        exact (div_le_iff₀ hpos).mp hle |>.trans_eq (mul_comm _ _)
    · rcases eq_or_ne (mFun A xStar) ⊥ with hbot | hnbot
      · rw [hbot, EReal.mul_bot_of_pos (by exact_mod_cast hpos)]
        exact bot_le
      · have hcoe : ((mFun A xStar).toReal : EReal) = mFun A xStar :=
          EReal.coe_toReal (mFun_ne_top hA xStar) hnbot
        rw [← hcoe, ← EReal.coe_mul, coe_le_mFun_iff]
        rintro _ ⟨a, ha, rfl⟩
        rw [map_smul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (coe_le_mFun_iff.mp hcoe.le a ha) ht

/-- Superadditivity of `mFun A` in the dual functional:
`mFun A f + mFun A g ≤ mFun A (f + g)`. -/
lemma mFun_add_le (A : Set X) (f g : StrongDual ℝ X) :
    mFun A f + mFun A g ≤ mFun A (f + g) := by
  rw [mFun_def (A := A) (xStar := f + g), le_sInf_iff]
  rintro _ ⟨a, ha, rfl⟩
  change mFun A f + mFun A g ≤ ((f a + g a : ℝ) : EReal)
  rw [EReal.coe_add]
  exact add_le_add (mFun_le_apply ha) (mFun_le_apply ha)

/-- Positive homogeneity of `mFun A` in the dual functional:
for `0 ≤ t`, `mFun A (t • f) = (t : EReal) * mFun A f`. -/
lemma mFun_smul_dual_nonneg {A : Set X} (hA : A.Nonempty) {t : ℝ} (ht : 0 ≤ t)
    (f : StrongDual ℝ X) :
    mFun A (t • f) = (t : EReal) * mFun A f := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [mFun_def, hA.image_const]
  · apply le_antisymm
    · rcases eq_or_ne (mFun A (t • f)) ⊥ with hbot | hnbot
      · rw [hbot]; exact bot_le
      · have hcoe : ((mFun A (t • f)).toReal : EReal) = mFun A (t • f) :=
          EReal.coe_toReal (mFun_ne_top hA _) hnbot
        set r := (mFun A (t • f)).toReal
        have hr : ∀ a ∈ A, r / t ≤ f a := fun a ha ↦ by
          have h1 := coe_le_mFun_iff.mp hcoe.le a ha
          change r ≤ t * f a at h1
          exact (div_le_iff₀ hpos).mpr (by linarith)
        have hbdd : BddBelow (f '' A) := ⟨r / t, by rintro _ ⟨a, ha, rfl⟩; exact hr a ha⟩
        rw [mFun_eq_coe_sInf hA hbdd, ← EReal.coe_mul, ← hcoe, EReal.coe_le_coe_iff]
        have hle := le_csInf (hA.image (⇑f)) (by rintro _ ⟨a, ha, rfl⟩; exact hr a ha)
        exact (div_le_iff₀ hpos).mp hle |>.trans_eq (mul_comm _ _)
    · rcases eq_or_ne (mFun A f) ⊥ with hbot | hnbot
      · rw [hbot, EReal.mul_bot_of_pos (by exact_mod_cast hpos)]
        exact bot_le
      · have hcoe : ((mFun A f).toReal : EReal) = mFun A f :=
          EReal.coe_toReal (mFun_ne_top hA f) hnbot
        rw [← hcoe, ← EReal.coe_mul, coe_le_mFun_iff]
        intro a ha
        change t * _ ≤ t * f a
        exact mul_le_mul_of_nonneg_left (coe_le_mFun_iff.mp hcoe.le a ha) ht

/-- `mFun A` is weak-star upper semicontinuous on `WeakDual ℝ X`. -/
theorem upperSemicontinuous_mFun (A : Set X) :
    UpperSemicontinuous (fun w : WeakDual ℝ X ↦ mFun A w.toStrongDual) := by
  intro w c hc
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp [mFun_def] at hc
  · have hlt : ∃ y ∈ (fun a : X ↦ (w.toStrongDual a : EReal)) '' A, y < c := by
      by_contra! hge
      exact hc.not_ge (le_sInf hge)
    obtain ⟨_, ⟨a, ha, rfl⟩, hya⟩ := hlt
    have hev : ∀ᶠ w' : WeakDual ℝ X in 𝓝 w, (w'.toStrongDual a : EReal) < c := by
      rcases eq_or_ne c ⊤ with rfl | hc_top
      · exact Eventually.of_forall fun u ↦ EReal.coe_lt_top (u.toStrongDual a)
      · rcases eq_or_ne c ⊥ with rfl | hc_bot
        · exact False.elim (EReal.coe_ne_bot _ (eq_bot_iff.mpr hya.le))
        · have hcoe : ((c.toReal : ℝ) : EReal) = c := EReal.coe_toReal hc_top hc_bot
          rw [← hcoe] at hya ⊢
          have hr : w a < c.toReal := EReal.coe_lt_coe_iff.mp hya
          have hcont : Continuous fun u : WeakDual ℝ X ↦ u a := WeakDual.eval_continuous a
          filter_upwards [hcont.continuousAt.eventually (Iio_mem_nhds hr)] with u hu
          exact EReal.coe_lt_coe_iff.mpr hu
    filter_upwards [hev] with u hu
    exact (mFun_le_apply ha).trans_lt hu

end TildeAndBoundedness

section Excess

variable {X : Type*} [NormedAddCommGroup X]

/-- The excess `e(A, B) = \sup_{x \in A} d(x, B)` in `ℝ≥0∞`. -/
noncomputable def excess (A B : Set X) : ℝ≥0∞ :=
  ⨆ x ∈ A, Metric.infEDist x B

/-- Definitional equality for `excess`. -/
lemma excess_def (A B : Set X) :
    excess A B = ⨆ x ∈ A, Metric.infEDist x B := rfl

/-- `excess ∅ B = 0`. -/
@[simp] lemma excess_empty_left (B : Set X) : excess ∅ B = 0 := by
  simp [excess_def]

/-- Upper bound characterization of `excess`. -/
lemma excess_le_iff {A B : Set X} {r : ℝ≥0∞} :
    excess A B ≤ r ↔ ∀ x ∈ A, Metric.infEDist x B ≤ r := by
  simp [excess_def]

/-- `excess A B ≤ Metric.hausdorffEDist A B`. -/
lemma excess_le_hausdorffEDist (A B : Set X) : excess A B ≤ Metric.hausdorffEDist A B :=
  excess_le_iff.mpr fun _ hx ↦ Metric.infEDist_le_hausdorffEDist_of_mem hx

/-- `excess A B < ⊤` iff `dist(x, B)` is uniformly bounded over `x ∈ A` (for nonempty `A, B`). -/
lemma excess_lt_top_iff {A B : Set X} (hB : B.Nonempty) :
    excess A B < ⊤ ↔ ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ A, Metric.infDist x B ≤ M := by
  constructor
  · intro hlt
    have hne : excess A B ≠ ⊤ := hlt.ne
    refine ⟨(excess A B).toReal, ENNReal.toReal_nonneg, fun x hx ↦ ?_⟩
    have h1 : Metric.infEDist x B ≤ excess A B := le_biSup (fun y ↦ Metric.infEDist y B) hx
    exact ENNReal.toReal_mono hne h1
  · rintro ⟨M, _, hle⟩
    refine lt_of_le_of_lt (excess_le_iff.mpr fun x hx ↦ ?_) (ENNReal.ofReal_lt_top (r := M))
    have hnd := hle x hx
    have hnt := Metric.infEDist_ne_top hB (x := x)
    have hcoe : Metric.infEDist x B = ENNReal.ofReal (Metric.infDist x B) :=
      (ENNReal.ofReal_toReal hnt).symm
    rw [hcoe]
    exact ENNReal.ofReal_le_ofReal hnd

end Excess

section ExcessBarrierRecession

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The barrier cone `bar C = {x* ∈ X* | BddAbove (x* '' C)}`. -/
def barrierCone (C : Set X) : PointedCone ℝ (StrongDual ℝ X) where
  carrier := {f : StrongDual ℝ X | BddAbove (f '' C)}
  zero_mem' := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, _, rfl⟩
    simp
  add_mem' {f g} hf hg := by
    rcases hf with ⟨M₁, hM₁⟩
    rcases hg with ⟨M₂, hM₂⟩
    refine ⟨M₁ + M₂, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    change f c + g c ≤ M₁ + M₂
    exact add_le_add (hM₁ ⟨c, hc, rfl⟩) (hM₂ ⟨c, hc, rfl⟩)
  smul_mem' c f hf := by
    rcases hf with ⟨M, hM⟩
    refine ⟨(c : ℝ) * M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    change (c : ℝ) * f x ≤ (c : ℝ) * M
    exact mul_le_mul_of_nonneg_left (hM ⟨x, hx, rfl⟩) c.2

/-- Definitional carrier equality for `barrierCone`. -/
lemma barrierCone_def (C : Set X) :
    (barrierCone C : Set (StrongDual ℝ X)) = {f : StrongDual ℝ X | BddAbove (f '' C)} := rfl

/-- Membership characterization for `barrierCone`. -/
@[simp, grind =] lemma mem_barrierCone {C : Set X} {f : StrongDual ℝ X} :
    f ∈ barrierCone C ↔ BddAbove (f '' C) := .rfl

/-- A set `C ⊆ X` is *hyperbolic* if `∃ ℓ ≥ 0, C ⊆ closedBall 0 ℓ + rec C`. -/
def IsHyperbolic (C : Set X) : Prop :=
  ∃ ℓ : ℝ, 0 ≤ ℓ ∧ C ⊆ Metric.closedBall (0 : X) ℓ + (Set.recessionCone ℝ C : Set X)

/-- Definitional equality for `IsHyperbolic`. -/
lemma isHyperbolic_def (C : Set X) :
    IsHyperbolic C =
      ∃ ℓ : ℝ, 0 ≤ ℓ ∧ C ⊆ Metric.closedBall (0 : X) ℓ + (Set.recessionCone ℝ C : Set X) := rfl

/-- Characterization of `IsHyperbolic`. -/
@[simp, grind =] lemma isHyperbolic_iff {C : Set X} :
    IsHyperbolic C ↔
      ∃ ℓ : ℝ, 0 ≤ ℓ ∧ C ⊆ Metric.closedBall (0 : X) ℓ + (Set.recessionCone ℝ C : Set X) := .rfl

/-- A set `C ⊆ X` is *pseudo-hyperbolic* if `bar C = (rec C)⁻`. -/
def IsPseudoHyperbolic (C : Set X) : Prop :=
  (barrierCone C : Set (StrongDual ℝ X)) =
    {f : StrongDual ℝ X | ∀ ⦃v : X⦄, v ∈ Set.recessionCone ℝ C → f v ≤ 0}

/-- Definitional equality for `IsPseudoHyperbolic`. -/
lemma isPseudoHyperbolic_def (C : Set X) :
    IsPseudoHyperbolic C =
      ((barrierCone C : Set (StrongDual ℝ X)) =
        {f : StrongDual ℝ X | ∀ ⦃v : X⦄, v ∈ Set.recessionCone ℝ C → f v ≤ 0}) := rfl

/-- Characterization of `IsPseudoHyperbolic`. -/
@[simp, grind =] lemma isPseudoHyperbolic_iff {C : Set X} :
    IsPseudoHyperbolic C ↔
      (barrierCone C : Set (StrongDual ℝ X)) =
        {f : StrongDual ℝ X | ∀ ⦃v : X⦄, v ∈ Set.recessionCone ℝ C → f v ≤ 0} := .rfl

/-- For a closed set `C`, `IsPseudoHyperbolic C` means `barrierCone C` equals `negDualCone` of
`rec C`. -/
lemma isPseudoHyperbolic_iff_eq_negDualCone {C : Set X} (hC : IsClosed C) :
    IsPseudoHyperbolic C ↔
      (barrierCone C : Set (StrongDual ℝ X)) =
        negDualCone ⟨Set.recessionCone ℝ C, Set.isClosed_recessionCone hC⟩ := by
  rfl

/-- For a nonempty closed convex set `C` and any `c ∈ C`,
`rec C = ⋂ α > 0, α • (C - {c})`. -/
theorem recessionCone_eq_iInter_smul_sub {C : Set X} (hCcl : IsClosed C) (hCconv : Convex ℝ C)
    {c : X} (hc : c ∈ C) :
    (Set.recessionCone ℝ C : Set X) =
      ⋂ (α : ℝ) (_ : 0 < α), α • (C - ({c} : Set X)) := by
  ext v
  simp only [SetLike.mem_coe, Set.mem_recessionCone, Set.mem_iInter, Set.mem_smul_set,
    Set.mem_sub, Set.mem_singleton_iff]
  constructor
  · intro hv α hα
    refine ⟨α⁻¹ • v, ⟨c + α⁻¹ • v, hv c hc α⁻¹ (inv_nonneg.mpr hα.le), c, rfl, ?_⟩, ?_⟩
    · rw [add_sub_cancel_left]
    · rw [smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
  · intro hv x hx t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa using hx
    · have hray : ∀ s : ℝ, 0 < s → c + s • v ∈ C := fun s hs ↦ by
        obtain ⟨y, ⟨a, ha, b, hbc, hab⟩, hy_eq⟩ := hv s⁻¹ (inv_pos.mpr hs)
        have hb : b = c := Set.mem_singleton_iff.mp hbc
        rw [hb] at hab
        rw [← hab] at hy_eq
        have hstep : a - c = s • v := by
          have h := congrArg (s • ·) hy_eq
          simpa [smul_smul, mul_inv_cancel₀ hs.ne'] using h
        rw [← hstep, add_sub_cancel]
        exact ha
      have hseq : ∀ n : ℕ, (1 - 1 / ((n : ℝ) + 1)) • x +
          (1 / ((n : ℝ) + 1)) • (c + ((n : ℝ) + 1) • (t • v)) ∈ C := fun n ↦ by
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h1 : (0 : ℝ) ≤ 1 - 1 / ((n : ℝ) + 1) := by
          rw [sub_nonneg]
          exact div_le_one_of_le₀ (by linarith) hn.le
        have h2 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        have hm := hray (((n : ℝ) + 1) * t) (mul_pos hn ht_pos)
        rw [← smul_smul] at hm
        exact hCconv hx hm h1 h2 (sub_add_cancel 1 _)
      have hsimp : ∀ n : ℕ, (1 - 1 / ((n : ℝ) + 1)) • x +
          (1 / ((n : ℝ) + 1)) • (c + ((n : ℝ) + 1) • (t • v)) =
          x + (1 / ((n : ℝ) + 1)) • (c - x) + t • v := fun n ↦ by
        have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
        rw [smul_add, smul_smul, one_div_mul_cancel hn, one_smul]
        module
      have htend : Tendsto (fun n : ℕ ↦ x + (1 / ((n : ℝ) + 1)) • (c - x) + t • v)
          atTop (𝓝 (x + t • v)) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) : ℝ) • (c - x))
            atTop (𝓝 (0 : X)) := by
          simpa [one_div, zero_smul] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul
              (tendsto_const_nhds (x := c - x))
        simpa using (tendsto_const_nhds.add h0).add tendsto_const_nhds
      exact hCcl.mem_of_tendsto htend (Eventually.of_forall fun n ↦ hsimp n ▸ hseq n)

/-- For a nonempty closed convex set `C`, `(bar C)⁻ = rec C`. -/
theorem negPredualCone_barrierCone {C : Set X} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) :
    (negPredualCone (barrierCone C : Set (StrongDual ℝ X)) : Set X) =
      (Set.recessionCone ℝ C : Set X) := by
  ext v
  simp only [SetLike.mem_coe, mem_negPredualCone, mem_barrierCone, Set.mem_recessionCone]
  constructor
  · intro hv x hx t ht
    by_contra hnot
    obtain ⟨f, u, hfu, hvt⟩ := geometric_hahn_banach_closed_point hCconv hCcl hnot
    have hfbdd : BddAbove (f '' C) := ⟨u, by rintro _ ⟨c, hc, rfl⟩; exact (hfu c hc).le⟩
    have hfv : f v ≤ 0 := hv hfbdd
    have hfx : f x < u := hfu x hx
    rw [map_add, map_smul, smul_eq_mul] at hvt
    have hpos : 0 < t * f v := by linarith
    have hnonpos : t * f v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hfv
    linarith
  · intro hv f ⟨M, hM⟩
    obtain ⟨c, hc⟩ := hCne
    by_contra! hpos
    obtain ⟨n, hn⟩ := exists_nat_gt ((M - f c) / f v)
    have hmem : c + (n : ℝ) • v ∈ C := hv c hc n (Nat.cast_nonneg n)
    have hle : f (c + (n : ℝ) • v) ≤ M := hM ⟨_, hmem, rfl⟩
    rw [map_add, map_smul, smul_eq_mul] at hle
    have hgt : M - f c < (n : ℝ) * f v := (div_lt_iff₀ hpos).mp hn
    linarith

/-- For a nonempty closed convex set `C`, `cl_{w*}(bar C) = (rec C)⁻`. -/
theorem weakStarClosure_barrierCone {C : Set X} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) :
    weakStarClosure (barrierCone C : Set (StrongDual ℝ X)) =
      {f : StrongDual ℝ X | ∀ ⦃v : X⦄, v ∈ Set.recessionCone ℝ C → f v ≤ 0} := by
  let negBar : PointedCone ℝ (StrongDual ℝ X) :=
    { carrier := {f : StrongDual ℝ X | -f ∈ barrierCone C}
      zero_mem' := by
        refine ⟨0, ?_⟩
        rintro _ ⟨_, _, rfl⟩
        simp
      add_mem' {f g} hf hg := by
        change -(f + g) ∈ barrierCone C
        rw [neg_add]
        exact (barrierCone C).add_mem hf hg
      smul_mem' c {f} hf := by
        change -(c.1 • f) ∈ barrierCone C
        rw [← smul_neg]
        exact (barrierCone C).smul_mem c.2 hf }
  have hpre : (predualCone (negBar : Set (StrongDual ℝ X)) : Set X) =
      (Set.recessionCone ℝ C : Set X) := by
    rw [← negPredualCone_barrierCone hCne hCcl hCconv]
    ext v
    simp only [SetLike.mem_coe, mem_predualCone, mem_negPredualCone]
    constructor
    · intro hv f hf
      have hneg : -(-f) ∈ barrierCone C := by simpa using hf
      have hle := hv (show -f ∈ negBar from hneg)
      simpa using hle
    · intro hv f hf
      have hle := hv hf
      simpa using hle
  have hbip := weakStarBipolar_eq_weakStarClosure negBar
  have hbip_eq : (bipolarDualCone (negBar : Set (StrongDual ℝ X)) : Set (StrongDual ℝ X)) =
      {f : StrongDual ℝ X | ∀ ⦃v : X⦄, v ∈ Set.recessionCone ℝ C → 0 ≤ f v} := by
    ext f
    rw [SetLike.mem_coe, mem_bipolarDualCone]
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hf v hv
      exact hf ((Set.ext_iff.mp hpre v).mpr hv)
    · intro hf x hx
      exact hf ((Set.ext_iff.mp hpre x).mp hx)
  let hneg_homeo : Homeomorph (WeakDual ℝ X) (WeakDual ℝ X) := Homeomorph.neg _
  have hcl_neg : weakStarClosure (barrierCone C : Set (StrongDual ℝ X)) =
      -(weakStarClosure (negBar : Set (StrongDual ℝ X))) := by
    ext f
    simp only [weakStarClosure_def, Set.mem_preimage, Set.mem_neg]
    have himg : StrongDual.toWeakDual '' (barrierCone C : Set (StrongDual ℝ X)) =
        hneg_homeo '' (StrongDual.toWeakDual '' (negBar : Set (StrongDual ℝ X))) := by
      ext w
      simp only [Set.mem_image, SetLike.mem_coe]
      constructor
      · rintro ⟨g, hg, rfl⟩
        refine ⟨-StrongDual.toWeakDual g, ⟨-g, ?_, map_neg _ _⟩, neg_neg _⟩
        change -(-g) ∈ barrierCone C
        simpa using hg
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        exact ⟨-g, hg, map_neg _ _⟩
    rw [himg, ← hneg_homeo.image_closure, Set.mem_image]
    constructor
    · rintro ⟨w, hw, hwf⟩
      have hneg : StrongDual.toWeakDual (-f) = w := by
        calc
          StrongDual.toWeakDual (-f) = -StrongDual.toWeakDual f := map_neg _ _
          _ = -(hneg_homeo w) := congrArg Neg.neg hwf.symm
          _ = -(-w) := rfl
          _ = w := neg_neg w
      rwa [hneg]
    · intro hf
      refine ⟨StrongDual.toWeakDual (-f), hf, ?_⟩
      change -StrongDual.toWeakDual (-f) = StrongDual.toWeakDual f
      rw [← map_neg, neg_neg]
  rw [hcl_neg, ← hbip, hbip_eq]
  ext f
  simp

end ExcessBarrierRecession

section ParetoAndConeConvexity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `a ∈ A` is a *Pareto minimum point* of `A` with respect to `K` if `(A - {a}) ∩ -K = {0}`. -/
def IsParetoMin (K : ProperCone ℝ X) (A : Set X) (a : X) : Prop :=
  a ∈ A ∧ ((A - ({a} : Set X)) ∩ -(K : Set X) = ({0} : Set X))

/-- Definitional equality for `IsParetoMin`. -/
lemma isParetoMin_def (K : ProperCone ℝ X) (A : Set X) (a : X) :
    IsParetoMin K A a = (a ∈ A ∧ ((A - ({a} : Set X)) ∩ -(K : Set X) = ({0} : Set X))) := rfl

/-- Characterization of `IsParetoMin`. -/
@[simp, grind =] lemma isParetoMin_iff {K : ProperCone ℝ X} {A : Set X} {a : X} :
    IsParetoMin K A a ↔ a ∈ A ∧ ((A - ({a} : Set X)) ∩ -(K : Set X) = ({0} : Set X)) := .rfl

/-- `a ∈ A` is a *weak Pareto minimum point* of `A` with respect to `K` if
`(A - {a}) ∩ -(int K) = ∅`. -/
def IsWeakParetoMin (K : ProperCone ℝ X) (A : Set X) (a : X) : Prop :=
  a ∈ A ∧ Disjoint (A - ({a} : Set X)) (-interior (K : Set X))

/-- Definitional equality for `IsWeakParetoMin`. -/
lemma isWeakParetoMin_def (K : ProperCone ℝ X) (A : Set X) (a : X) :
    IsWeakParetoMin K A a = (a ∈ A ∧ Disjoint (A - ({a} : Set X)) (-interior (K : Set X))) := rfl

/-- Characterization of `IsWeakParetoMin`. -/
@[simp, grind =] lemma isWeakParetoMin_iff {K : ProperCone ℝ X} {A : Set X} {a : X} :
    IsWeakParetoMin K A a ↔ a ∈ A ∧ Disjoint (A - ({a} : Set X)) (-interior (K : Set X)) := .rfl

/-- A dually `K`-bounded set `A` has the *dually `K`-minimality property* if every `x* ∈ K⁺`
attains its minimum on `A`. -/
def HasDuallyConeMinimality (K : ProperCone ℝ X) (A : Set X) : Prop :=
  IsDuallyConeBounded K A ∧ ∀ xStar ∈ K.strongDual, ∃ a ∈ A, ∀ b ∈ A, xStar a ≤ xStar b

/-- Definitional equality for `HasDuallyConeMinimality`. -/
lemma hasDuallyConeMinimality_def (K : ProperCone ℝ X) (A : Set X) :
    HasDuallyConeMinimality K A =
      (IsDuallyConeBounded K A ∧ ∀ xStar ∈ K.strongDual, ∃ a ∈ A, ∀ b ∈ A, xStar a ≤ xStar b) :=
  rfl

/-- Characterization of `HasDuallyConeMinimality`. -/
@[simp, grind =] lemma hasDuallyConeMinimality_iff {K : ProperCone ℝ X} {A : Set X} :
    HasDuallyConeMinimality K A ↔
      IsDuallyConeBounded K A ∧ ∀ xStar ∈ K.strongDual, ∃ a ∈ A, ∀ b ∈ A, xStar a ≤ xStar b := .rfl

/-- `A` is *`K`-convex* if `A + K` is convex. -/
def IsConeConvex (K : ProperCone ℝ X) (A : Set X) : Prop :=
  Convex ℝ (A + (K : Set X))

/-- Definitional equality for `IsConeConvex`. -/
lemma isConeConvex_def (K : ProperCone ℝ X) (A : Set X) :
    IsConeConvex K A = Convex ℝ (A + (K : Set X)) := rfl

/-- Characterization of `IsConeConvex`. -/
@[simp, grind =] lemma isConeConvex_iff {K : ProperCone ℝ X} {A : Set X} :
    IsConeConvex K A ↔ Convex ℝ (A + (K : Set X)) := .rfl

end ParetoAndConeConvexity

end Papers.arxiv_2601_07517
