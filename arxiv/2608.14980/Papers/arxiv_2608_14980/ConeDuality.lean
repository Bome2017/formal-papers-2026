module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lin Niu, Yi Wang, and Yufeng Zhang, "Birkhoff center and recurrent behavior of differentially
positive systems on a homogeneous space", arXiv:2608.14980 (v1), https://arxiv.org/abs/2608.14980.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Papers.arxiv_2608_14980.ChronologicalSets

import Mathlib.Analysis.Convex.Basic

/-!
# Cone-Field Duality and Self-Chronological Dichotomy Consequences

This module establishes the cone-reversal involution `negConeField C` (replacing each cone
`C.cone x` by `-C.cone x`) inside `Papers.«arxiv-2608.14980»`. Reversing the cone field preserves
pointedness, solidity, homogeneity, quasi-closedness, chronological continuity, and strong
differential positivity, while interchanging future and past causal/chronological sets and their
boundaries (`I⁺ ↔ I⁻`, `∂I⁺ ↔ ∂I⁻`).

This module also proves that on a homogeneous space, self-chronological membership `x ∈ I⁺(x)`
is `G`-invariant and forces `∂I⁺(x) = ∂I⁻(x) = ∅`.

## Main declarations

* `negConeField`, `negConeField_cone`, `negConeField_negConeField`.
* `conalLe_negConeField_iff`, `conalLt_negConeField_iff`, `conalSLe_negConeField_iff`.
* `chronologicalFuture_negConeField`, `chronologicalPast_negConeField`,
  `chronologicalFutureBoundary_negConeField`, `chronologicalPastBoundary_negConeField`.
* `IsHomogeneousSDPSystem.negConeField`.
* `IsHomogeneousSDPSystem.conalSLe_self_iff`,
  `IsHomogeneousSDPSystem.chronologicalBoundary_eq_empty_of_mem_self`.

## Source correspondence

* Supports the symmetric future/past (`I⁺ ↔ I⁻`, `∂I⁺ ↔ ∂I⁻`) reductions in Subsections 4.2–4.4
  and Section 5 of `arXiv:2608.14980v1` (`NWZ-SDP-Birk.tex`).
-/

@[expose] public section

namespace Papers.arxiv_2608_14980

open Bundle Filter Function Manifold Metric Set TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold Pointwise Topology

section NegConeField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The negated cone field `x ↦ -C.cone x`, reversing the conal order and interchanging future and
past chronological sets. -/
noncomputable def negConeField (C : ConeField I M) : ConeField I M where
  cone x := -C.cone x

lemma negConeField_def (C : ConeField I M) :
    negConeField C = ⟨fun x ↦ -C.cone x⟩ := rfl

@[simp, grind =]
lemma negConeField_cone (C : ConeField I M) (x : M) :
    (negConeField C).cone x = -C.cone x := rfl

@[simp]
theorem negConeField_negConeField (C : ConeField I M) :
    negConeField (negConeField C) = C := by
  ext x v
  simp

private lemma interior_neg_cone (C : ConeField I M) (x : M) :
    interior (-C.cone x) = -interior (C.cone x) := by
  have him : ∀ s : Set (TangentSpace I x), ⇑(Homeomorph.neg (TangentSpace I x)) '' s = -s := by
    intro s; ext v; simp [Set.mem_neg]
  have h := ((Homeomorph.neg (TangentSpace I x)).image_interior (C.cone x)).symm
  rwa [him (C.cone x), him (interior (C.cone x))] at h

private lemma isClosedConvexPointedSolidCone_neg {F : Type*} [TopologicalSpace F]
    [AddCommGroup F] [Module ℝ F] [IsTopologicalAddGroup F]
    {K : Set F} (hK : IsClosedConvexPointedSolidCone K) :
    IsClosedConvexPointedSolidCone (-K) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have hcl := (Homeomorph.neg F).isClosed_image.mpr hK.1.isClosed
    have him : ⇑(Homeomorph.neg F) '' K = -K := by ext x; simp [Set.mem_neg]
    rwa [him] at hcl
  · exact hK.1.convex.neg
  · simpa using hK.1.zero_mem
  · intro c hc v hv
    rw [Set.mem_neg, ← smul_neg]
    exact hK.1.smul_mem hc hv
  · intro v hv hnv
    rw [Set.mem_neg] at hv
    rw [Set.mem_neg, neg_neg] at hnv
    exact hK.1.eq_zero_of_neg_mem hnv hv
  · obtain ⟨u, hu⟩ := hK.nonempty_interior
    refine ⟨-u, ?_⟩
    have him := (Homeomorph.neg F).image_interior K
    have him' : (- · : F → F) '' interior K = interior (-K) := by
      simpa using him
    rw [← him']
    exact ⟨u, hu, rfl⟩

/-- Negating a pointed solid cone field preserves pointedness and solidity. -/
theorem ConeField.IsPointedSolid.negConeField {C : ConeField I M} (hC : C.IsPointedSolid) :
    (negConeField C).IsPointedSolid := fun x ↦ isClosedConvexPointedSolidCone_neg (hC x)

/-- Negating a homogeneous cone field preserves `G`-homogeneity. -/
theorem IsHomogeneousConeField.negConeField {G : Type*} [SMul G M] {C : ConeField I M}
    (hC : IsHomogeneousConeField G C) :
    IsHomogeneousConeField G (negConeField C) := by
  intro g x
  ext w
  simp only [negConeField_cone, mem_image, Set.mem_neg]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [← map_neg]
    have hmem : mfderiv I I (g • ·) x (-v) ∈ C.cone (g • x) := by
      rw [← hC g x]
      exact ⟨-v, hv, rfl⟩
    exact hmem
  · intro hw
    have hw' : -w ∈ C.cone (g • x) := hw
    rw [← hC g x] at hw'
    rcases hw' with ⟨v, hv, hv_eq⟩
    refine ⟨-v, by simpa using hv, ?_⟩
    rw [map_neg, hv_eq, neg_neg]

private lemma isConalCurveOn_negConeField_rev_aux {C₁ C₂ : ConeField I M}
    (hneg : ∀ x : M, ∀ v ∈ C₁.cone x, -v ∈ C₂.cone x)
    {γ : ℝ → M} {a b : ℝ} (hγ : IsConalCurveOn C₁ γ a b) :
    IsConalCurveOn C₂ (fun s ↦ γ (a + b - s)) a b := by
  have hrev : ∀ u v : ℝ, IsConalCurveOn C₁ γ u v →
      IsConalCurveOn C₂ (fun s ↦ γ (a + b - s)) (a + b - v) (a + b - u) := by
    intro u v huv
    refine huv.induction_on
      (P := fun u v ↦ IsConalCurveOn C₂ (fun s ↦ γ (a + b - s)) (a + b - v) (a + b - u))
      (fun u' v' huv' hpiece hvel ↦ ?_)
      (fun u' v' w' _ _ h1 h2 ↦ h2.trans h1)
    let ψ : ℝ → ℝ := fun s ↦ a + b - s
    have hlt : ψ v' < ψ u' := by dsimp [ψ]; linarith
    have hψ_cont : ContDiff ℝ 1 ψ := contDiff_const.sub contDiff_id
    have hψ_deriv : ∀ t : ℝ, HasDerivWithinAt ψ (-1) univ t := fun t ↦
      ((hasDerivAt_id t).const_sub (a + b)).hasDerivWithinAt
    have hmaps : MapsTo ψ (Icc (ψ v') (ψ u')) (Icc u' v') := fun t ht ↦ by
      dsimp [ψ] at ht ⊢; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine IsConalCurveOn.of_contMDiffOn hlt
      (hpiece.comp hψ_cont.contMDiff.contMDiffOn hmaps) fun t ht ↦ ?_
    change curveVelocityWithin I (γ ∘ ψ) (Icc (ψ v') (ψ u')) t ∈ C₂.cone (γ (ψ t))
    rw [curveVelocityWithin_comp ((hψ_deriv t).mono (subset_univ _)) hmaps
      (hpiece.mdifferentiableOn one_ne_zero (ψ t) (hmaps ht)) (uniqueDiffOn_Icc hlt t ht)]
    simpa [neg_one_smul] using hneg (γ (ψ t)) _ (hvel (ψ t) (hmaps ht))
  simpa [sub_sub_cancel, add_sub_cancel_right] using hrev a b hγ

/-- Reversing parametrization converts a conal curve for `C` on `[0, 1]` into a conal curve for
`negConeField C` on `[0, 1]`. -/
theorem isConalCurveOn_negConeField_rev {C : ConeField I M} {γ : ℝ → M}
    (hγ : IsConalCurveOn C γ 0 1) :
    IsConalCurveOn (negConeField C) (fun s ↦ γ (1 - s)) 0 1 := by
  have h := isConalCurveOn_negConeField_rev_aux (C₁ := C) (C₂ := negConeField C)
    (fun x v hv ↦ by simpa [negConeField_cone, Set.mem_neg, neg_neg] using hv) hγ
  simpa [zero_add] using h

/-- Reversing parametrization converts a strictly conal curve for `C` on `[0, 1]` into a strictly
conal curve for `negConeField C` on `[0, 1]`. -/
theorem isStrictlyConalCurveOn_negConeField_rev {C : ConeField I M} {γ : ℝ → M}
    (hγ : IsStrictlyConalCurveOn C γ 0 1) :
    IsStrictlyConalCurveOn (negConeField C) (fun s ↦ γ (1 - s)) 0 1 := by
  have hrev : ∀ u v : ℝ, IsStrictlyConalCurveOn C γ u v →
      IsStrictlyConalCurveOn (negConeField C)
        (fun s ↦ γ (1 - s)) (1 - v) (1 - u) := by
    intro u v huv
    refine huv.induction_on
      (P := fun u v ↦ IsStrictlyConalCurveOn (negConeField C)
        (fun s ↦ γ (1 - s)) (1 - v) (1 - u))
      (fun u' v' huv' hpiece hvel ↦ ?_)
      (fun u' v' w' _ _ h1 h2 ↦ h2.trans h1)
    let ψ : ℝ → ℝ := fun s ↦ 1 - s
    have hlt : ψ v' < ψ u' := by dsimp [ψ]; linarith
    have hψ_cont : ContDiff ℝ 1 ψ := contDiff_const.sub contDiff_id
    have hψ_deriv : ∀ t : ℝ, HasDerivWithinAt ψ (-1) univ t := fun t ↦
      ((hasDerivAt_id t).const_sub 1).hasDerivWithinAt
    have hmaps : MapsTo ψ (Icc (ψ v') (ψ u')) (Icc u' v') := fun t ht ↦ by
      dsimp [ψ] at ht ⊢; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine IsStrictlyConalCurveOn.of_contMDiffOn hlt
      (hpiece.comp hψ_cont.contMDiff.contMDiffOn hmaps) fun t ht ↦ ?_
    change curveVelocityWithin I (γ ∘ ψ) (Icc (ψ v') (ψ u')) t ∈
      interior ((negConeField C).cone (γ (ψ t)))
    rw [curveVelocityWithin_comp ((hψ_deriv t).mono (subset_univ _)) hmaps
      (hpiece.mdifferentiableOn one_ne_zero (ψ t) (hmaps ht)) (uniqueDiffOn_Icc hlt t ht)]
    rw [negConeField_cone, interior_neg_cone, Set.mem_neg, neg_one_smul, neg_neg]
    exact hvel (ψ t) (hmaps ht)
  simpa using hrev 0 1 hγ

@[simp, grind =]
theorem conalLe_negConeField_iff {C : ConeField I M} {x y : M} :
    ConalLe (negConeField C) x y ↔ ConalLe C y x := by
  constructor
  · rintro ⟨γ, hγ, h0, h1⟩
    have hγ' := isConalCurveOn_negConeField_rev hγ
    rw [negConeField_negConeField] at hγ'
    exact ⟨fun s ↦ γ (1 - s), hγ', by simpa using h1, by simpa using h0⟩
  · rintro ⟨γ, hγ, h0, h1⟩
    exact ⟨fun s ↦ γ (1 - s), isConalCurveOn_negConeField_rev hγ,
      by simpa using h1, by simpa using h0⟩

@[grind =]
theorem conalLt_negConeField_iff {C : ConeField I M} {x y : M} :
    ConalLt (negConeField C) x y ↔ ConalLt C y x := by
  simp only [conalLt_iff, conalLe_negConeField_iff, ne_eq, eq_comm]

@[simp, grind =]
theorem conalSLe_negConeField_iff {C : ConeField I M} {x y : M} :
    ConalSLe (negConeField C) x y ↔ ConalSLe C y x := by
  constructor
  · rintro ⟨γ, hγ, h0, h1⟩
    have hγ' := isStrictlyConalCurveOn_negConeField_rev hγ
    rw [negConeField_negConeField] at hγ'
    exact ⟨fun s ↦ γ (1 - s), hγ', by simpa using h1, by simpa using h0⟩
  · rintro ⟨γ, hγ, h0, h1⟩
    exact ⟨fun s ↦ γ (1 - s), isStrictlyConalCurveOn_negConeField_rev hγ,
      by simpa using h1, by simpa using h0⟩

@[simp] theorem causalFuture_negConeField (C : ConeField I M) (p : M) :
    causalFuture (negConeField C) p = causalPast C p := by ext q; simp
@[simp] theorem causalPast_negConeField (C : ConeField I M) (p : M) :
    causalPast (negConeField C) p = causalFuture C p := by ext q; simp
@[simp] theorem chronologicalFuture_negConeField (C : ConeField I M) (p : M) :
    chronologicalFuture (negConeField C) p = chronologicalPast C p := by ext q; simp
@[simp] theorem chronologicalPast_negConeField (C : ConeField I M) (p : M) :
    chronologicalPast (negConeField C) p = chronologicalFuture C p := by ext q; simp

@[simp]
theorem chronologicalFutureBoundary_negConeField (C : ConeField I M) (p : M) :
    chronologicalFutureBoundary (negConeField C) p = chronologicalPastBoundary C p := by
  simp [chronologicalFutureBoundary_def, chronologicalPastBoundary_def]

@[simp]
theorem chronologicalPastBoundary_negConeField (C : ConeField I M) (p : M) :
    chronologicalPastBoundary (negConeField C) p = chronologicalFutureBoundary C p := by
  simp [chronologicalFutureBoundary_def, chronologicalPastBoundary_def]

theorem areConalOrdered_negConeField_iff {C : ConeField I M} {x y : M} :
    AreConalOrdered (negConeField C) x y ↔ AreConalOrdered C x y := by
  simp [areConalOrdered_iff, or_comm]

theorem areStronglyConalOrdered_negConeField_iff {C : ConeField I M} {x y : M} :
    AreStronglyConalOrdered (negConeField C) x y ↔ AreStronglyConalOrdered C x y := by
  simp [areStronglyConalOrdered_iff, or_comm]

theorem areConalUnordered_negConeField_iff {C : ConeField I M} {x y : M} :
    AreConalUnordered (negConeField C) x y ↔ AreConalUnordered C x y := by
  simp [areConalUnordered_iff, and_comm]

/-- Quasi-closedness of the conal order is preserved by `negConeField`. -/
theorem ConeField.IsQuasiClosedConalOrder.negConeField {C : ConeField I M}
    (hqc : C.IsQuasiClosedConalOrder) :
    (negConeField C).IsQuasiClosedConalOrder := by
  rw [ConeField.isQuasiClosedConalOrder_iff]
  intro x y u v hu hv huv
  rw [conalLe_negConeField_iff]
  exact hqc hv hu fun n ↦ (conalSLe_negConeField_iff).mp (huv n)

/-- Continuity of chronological future/past sets is preserved by `negConeField`. -/
theorem HasContinuousChronologicalSets.negConeField {C : ConeField I M}
    (hcc : HasContinuousChronologicalSets C) :
    HasContinuousChronologicalSets (arxiv_2608_14980.negConeField C) := by
  have hf : chronologicalFuture (arxiv_2608_14980.negConeField C) = chronologicalPast C := by
    ext p q; simp
  have hp : chronologicalPast (arxiv_2608_14980.negConeField C) = chronologicalFuture C := by
    ext p q; simp
  exact ⟨hf ▸ hcc.2, hp ▸ hcc.1⟩

/-- Differential positivity of a map family `φ` is preserved by `negConeField`. -/
theorem IsDiffPositive.negConeField {C : ConeField I M} {φ : ℝ → M → M}
    (hφ : IsDiffPositive C φ) :
    IsDiffPositive (negConeField C) φ := by
  intro t ht x
  refine ⟨(hφ t ht x).1, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  change mfderiv I I (φ t) x v ∈ -C.cone (φ t x)
  rw [Set.mem_neg, ← map_neg]
  exact (hφ t ht x).2 ⟨-v, hv, rfl⟩

/-- Strong differential positivity of a map family `φ` is preserved by `negConeField`. -/
theorem IsStronglyDiffPositive.negConeField {C : ConeField I M} {φ : ℝ → M → M}
    (hφ : IsStronglyDiffPositive C φ) :
    IsStronglyDiffPositive (arxiv_2608_14980.negConeField C) φ := by
  refine ⟨IsDiffPositive.negConeField hφ.1, fun t ht x ↦ ⟨(hφ.2 t ht x).1, ?_⟩⟩
  rintro _ ⟨v, ⟨hv, hv0⟩, rfl⟩
  rw [negConeField_cone, interior_neg_cone, Set.mem_neg, ← map_neg]
  exact (hφ.2 t ht x).2 ⟨-v, ⟨hv, neg_ne_zero.mpr hv0⟩, rfl⟩

end NegConeField

namespace IsHomogeneousSDPSystem

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G} [I_G.Boundaryless]
  {G : Type*} [Group G] [PseudoMetricSpace G] [ChartedSpace H_G G] [LieGroup I_G ∞ G]
  [ConnectedSpace G]
  [RiemannianBundle (fun g : G ↦ TangentSpace I_G g)] [IsRiemannianManifold I_G G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MulAction G M] [ContMDiffSMul I_G I ∞ G M] [MulAction.IsPretransitive G M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {C : ConeField I M} {φ : Flow ℝ M}

/-- **Cone-reversal duality for `IsHomogeneousSDPSystem`**: negating the cone field `C` yields
another homogeneous strongly differentially positive system with `I⁺ ↔ I⁻` and `∂I⁺ ↔ ∂I⁻`. -/
theorem negConeField (hs : IsHomogeneousSDPSystem I_G G I M C φ) :
    IsHomogeneousSDPSystem I_G G I M (Papers.arxiv_2608_14980.negConeField C) φ where
  hMetricG := hs.hMetricG
  hMetricM := hs.hMetricM
  hSolid := ConeField.IsPointedSolid.negConeField hs.hSolid
  hHomog := hs.hHomog.negConeField
  hQuasiClosed := ConeField.IsQuasiClosedConalOrder.negConeField hs.hQuasiClosed
  hChronoCont := hs.hChronoCont.negConeField
  hFlowC1 := hs.hFlowC1
  hSDP := IsStronglyDiffPositive.negConeField hs.hSDP
  hCompactOrbit := hs.hCompactOrbit

/-- On a homogeneous conal manifold, strict self-comparability `ConalSLe C x x` is independent of
the basepoint `x : M`. -/
theorem conalSLe_self_iff (hs : IsHomogeneousSDPSystem I_G G I M C φ) (x y : M) :
    ConalSLe C x x ↔ ConalSLe C y y := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
  exact (hs.conalSLe_smul_iff g x x).symm

/-- On a homogeneous conal manifold, if `x ∈ I⁺(x) ∪ I⁻(x)`, then both chronological boundaries
`∂I⁺(x)` and `∂I⁻(x)` are empty. -/
theorem chronologicalBoundary_eq_empty_of_mem_self
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x : M}
    (hx : x ∈ chronologicalFuture C x ∪ chronologicalPast C x) :
    chronologicalFutureBoundary C x = ∅ ∧ chronologicalPastBoundary C x = ∅ := by
  have hself : ∀ y : M, ConalSLe C y y := fun y ↦ by
    rw [← hs.conalSLe_self_iff x y]
    rcases hx with h | h <;> exact h
  have hcl : ∀ (C' : ConeField I M), IsHomogeneousSDPSystem I_G G I M C' φ →
      (∀ y : M, ConalSLe C' y y) →
      chronologicalFutureBoundary C' x = ∅ := by
    intro C' hs' hself'
    rw [chronologicalFutureBoundary_def, Set.sdiff_eq_empty]
    intro y hy
    obtain ⟨U, V, hU, hV, hyU, hyV, hsub⟩ :=
      exists_nhds_conalSLe_of_conalSLe hs'.hSolid hs'.isContinuous (hself' y)
    obtain ⟨u, huU, huI⟩ := mem_closure_iff.mp hy U hU hyU
    exact (huI : ConalSLe C' x u).trans hs'.hSolid (hsub u huU y hyV)
  refine ⟨hcl C hs hself, ?_⟩
  rw [← chronologicalFutureBoundary_negConeField]
  exact hcl (Papers.arxiv_2608_14980.negConeField C) hs.negConeField
    fun y ↦ (conalSLe_negConeField_iff).mpr (hself y)

end IsHomogeneousSDPSystem

end Papers.arxiv_2608_14980

end
