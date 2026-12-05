module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Caviglia, Luca Mesiti, and
   Tim Van der Linden, "A two-categorical Snake Lemma", arXiv:2609.06428 (v1),
   https://arxiv.org/abs/2609.06428v1. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Papers.arxiv_2609_06428.LatticeFoundations

import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.Module.FiniteDimension

open scoped ENNReal

/-!
# Hilbert Subspace Lattices, Mackey's Dual Modularity, and Non-Modularity

This module formalizes the Hilbert-lattice results of Section 9.7 (`\label{SS:NSDHilbert}`) on
`ClosedSubmodule ℂ H` for a complex Hilbert space `H`:

1. **Orthocomplementation and interval closure**: `ClosedSubmodule.orthogonalOrderIso` gives the
   order anti-isomorphism `ClosedSubmodule ℂ H ≃o (ClosedSubmodule ℂ H)ᵒᵈ`, and
   `ClosedSubmodule.iccOrderIso` proves that every closed interval `[P, Q]` in
   `ClosedSubmodule ℂ H` is order-isomorphic to
   `ClosedSubmodule ℂ ↥(Q.toSubmodule ⊓ P.toSubmoduleᗮ)`.
2. **Mackey's theorem and transposition-symmetry (`\label{P:HilbertSymmetric}`)**:
   `ClosedSubmodule.isDualModularPair_iff_isClosed_sup` characterizes dual modular pairs `M*(A, B)`
   by closedness of `A.toSubmodule ⊔ B.toSubmodule`,
   `ClosedSubmodule.bijective_transpositionMap_iff`
   characterizes bijectivity of `transpositionMap A B` by closedness of both `A + B` and `Aᗮ + Bᗮ`,
   and `ClosedSubmodule.isTranspositionSymmetric` proves that `ClosedSubmodule ℂ H` is
   transposition-symmetric for every complex Hilbert space `H`.
3. **Infinite-dimensional counterexample (`\label{T:HilbertModel}`)**: on
   `H = lp (fun _ : ULift.{u} ℕ ↦ ℂ) 2`, we construct closed subspaces `A` and `B` whose vector sum
   is not closed, yielding `¬ IsDualModularPair A B`, `¬ Function.Bijective (transpositionMap A B)`,
   and `¬ IsModularLattice (ClosedSubmodule ℂ (lp (fun _ : ULift.{u} ℕ ↦ ℂ) 2))`.

## Main declarations

- `ClosedSubmodule.orthogonalOrderIso`, `ClosedSubmodule.iccOrderIso`
- `ClosedSubmodule.isDualModularPair_iff_isClosed_sup`,
  `ClosedSubmodule.isModularPair_iff_isClosed_sup_orthogonal`,
  `ClosedSubmodule.bijective_transpositionMap_iff`,
  `ClosedSubmodule.isTranspositionSymmetric`
- `ClosedSubmodule.hilbertCounterexampleSpace`, `ClosedSubmodule.hilbertSubspaceA`,
  `ClosedSubmodule.hilbertSubspaceB`, `ClosedSubmodule.not_isClosed_sup_hilbertSubspace`,
  `ClosedSubmodule.not_isDualModularPair_hilbertSubspace`,
  `ClosedSubmodule.not_bijective_transpositionMap_hilbertSubspace`,
  `ClosedSubmodule.not_isModularLattice_lp`

## Source correspondence

- Line 2457 (interval closure): `ClosedSubmodule.iccOrderIso`
- `\label{P:HilbertSymmetric}`: `ClosedSubmodule.isDualModularPair_iff_isClosed_sup`,
  `ClosedSubmodule.bijective_transpositionMap_iff`, `ClosedSubmodule.isTranspositionSymmetric`
- `\label{T:HilbertModel}`: `ClosedSubmodule.not_isClosed_sup_hilbertSubspace`,
  `ClosedSubmodule.not_bijective_transpositionMap_hilbertSubspace`,
  `ClosedSubmodule.not_isModularLattice_lp`

-/

@[expose] public section

namespace Papers.arxiv_2609_06428

open _root_.ClosedSubmodule

universe u

namespace ClosedSubmodule

section HilbertOrder

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (H) in
/-- Orthocomplementation `K ↦ Kᗮ` as an order isomorphism
`ClosedSubmodule ℂ H ≃o (ClosedSubmodule ℂ H)ᵒᵈ`. -/
noncomputable def orthogonalOrderIso [CompleteSpace H] :
    ClosedSubmodule ℂ H ≃o (ClosedSubmodule ℂ H)ᵒᵈ where
  toFun K := OrderDual.toDual Kᗮ
  invFun K := (OrderDual.ofDual K)ᗮ
  left_inv K := orthogonal_orthogonal_eq K
  right_inv K := congrArg OrderDual.toDual (orthogonal_orthogonal_eq (OrderDual.ofDual K))
  map_rel_iff' {K₁ K₂} := by
    change K₂ᗮ ≤ K₁ᗮ ↔ K₁ ≤ K₂
    exact ⟨fun h ↦ by simpa [orthogonal_orthogonal_eq] using orthogonal_le h, orthogonal_le⟩

@[simp]
theorem orthogonalOrderIso_apply [CompleteSpace H] (K : ClosedSubmodule ℂ H) :
    orthogonalOrderIso H K = OrderDual.toDual Kᗮ := rfl

@[simp]
theorem orthogonalOrderIso_symm_apply [CompleteSpace H] (K : (ClosedSubmodule ℂ H)ᵒᵈ) :
    (orthogonalOrderIso H).symm K = (OrderDual.ofDual K)ᗮ := rfl

/-- Closedness of the direct sum `P ⊔ Y` when `P` is a closed subspace and `Y ≤ Pᗮ` is closed. -/
private theorem isClosed_sup_of_le_orthogonal {P Y : Submodule ℂ H}
    [P.HasOrthogonalProjection] (hY : IsClosed (Y : Set H)) (hYP : Y ≤ Pᗮ) :
    IsClosed ((P ⊔ Y : Submodule ℂ H) : Set H) := by
  have heq : ((P ⊔ Y : Submodule ℂ H) : Set H) =
      (fun x : H ↦ x - P.starProjection x) ⁻¹' (Y : Set H) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_preimage, Submodule.mem_sup]
    constructor
    · rintro ⟨p, hp, y, hy, rfl⟩
      have hproj : P.starProjection (p + y) = p := by
        rw [map_add, P.starProjection_eq_self_iff.mpr hp,
          P.starProjection_apply_eq_zero_iff.mpr (hYP hy), add_zero]
      rwa [hproj, add_sub_cancel_left]
    · intro hx
      refine ⟨P.starProjection x, P.starProjection_apply_mem x,
        x - P.starProjection x, hx, add_sub_cancel _ _⟩
  rw [heq]
  exact hY.preimage (continuous_id.sub P.starProjection.continuous)

/-- Every closed interval `[P, Q]` in `ClosedSubmodule ℂ H` is order-isomorphic to the Hilbert
lattice `ClosedSubmodule ℂ ↥(Q.toSubmodule ⊓ P.toSubmoduleᗮ)` (line 2457). -/
noncomputable def iccOrderIso [CompleteSpace H] {P Q : ClosedSubmodule ℂ H} (hPQ : P ≤ Q) :
    let _ : Fact (P ≤ Q) := ⟨hPQ⟩
    Set.Icc P Q ≃o ClosedSubmodule ℂ ↥(Q.toSubmodule ⊓ P.toSubmoduleᗮ) := by
  let _ : Fact (P ≤ Q) := ⟨hPQ⟩
  let W : ClosedSubmodule ℂ H := Q ⊓ Pᗮ
  let f : W →ₗᵢ[ℂ] H := W.toSubmodule.subtypeₗᵢ
  have map_closed : ∀ Y : ClosedSubmodule ℂ W,
      IsClosed ((Y.toSubmodule.map f.toLinearMap : Submodule ℂ H) : Set H) := fun Y ↦ by
    have hcomplete : IsComplete ((Y.toSubmodule.map f.toLinearMap : Submodule ℂ H) : Set H) := by
      have himg : ((Y.toSubmodule.map f.toLinearMap : Submodule ℂ H) : Set H) =
          f '' (Y : Set W) := rfl
      rw [himg, isComplete_image_iff f.isometry.isUniformInducing]
      exact Y.isClosed.isComplete
    exact hcomplete.isClosed
  have map_le_W : ∀ Y : ClosedSubmodule ℂ W,
      (⟨Y.toSubmodule.map f.toLinearMap, map_closed Y⟩ : ClosedSubmodule ℂ H) ≤ W := by
    rintro Y _ ⟨y, _, rfl⟩
    exact y.2
  have inv_mem : ∀ Y : ClosedSubmodule ℂ W,
      P ⊔ ⟨Y.toSubmodule.map f.toLinearMap, map_closed Y⟩ ∈ Set.Icc P Q := fun Y ↦
    ⟨le_sup_left, sup_le hPQ ((map_le_W Y).trans inf_le_left)⟩
  have to_sub : ∀ X : Set.Icc P Q,
      (X.1.toSubmodule.comap f.toLinearMap).map f.toLinearMap = X.1.toSubmodule ⊓ W.toSubmodule :=
    fun X ↦ by
      rw [Submodule.map_comap_eq, inf_comm]
      congr 1
      ext x
      exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have hsup_recover : ∀ X : Set.Icc P Q,
      P.toSubmodule ⊔ (X.1.toSubmodule.comap f.toLinearMap).map f.toLinearMap =
        X.1.toSubmodule := fun X ↦ by
    rw [to_sub X]
    have h1 : X.1.toSubmodule ⊓ W.toSubmodule = P.toSubmoduleᗮ ⊓ X.1.toSubmodule :=
      le_antisymm (le_inf (inf_le_right.trans inf_le_right) inf_le_left)
        (le_inf inf_le_right (le_inf (inf_le_right.trans X.2.2) inf_le_left))
    rw [h1]
    exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection X.2.1
  refine
    { toFun := fun X ↦
        ⟨X.1.toSubmodule.comap f.toLinearMap, X.1.isClosed.preimage f.continuous⟩
      invFun := fun Y ↦ ⟨P ⊔ ⟨Y.toSubmodule.map f.toLinearMap, map_closed Y⟩, inv_mem Y⟩
      left_inv := fun X ↦ Subtype.ext <| toSubmodule_injective <| by
        change (P ⊔ ⟨(X.1.toSubmodule.comap f.toLinearMap).map f.toLinearMap, _⟩).toSubmodule =
          X.1.toSubmodule
        rw [toSubmodule_sup]
        change (P.toSubmodule ⊔
            (X.1.toSubmodule.comap f.toLinearMap).map f.toLinearMap).topologicalClosure =
          X.1.toSubmodule
        rw [hsup_recover X]
        exact X.1.isClosed.submodule_topologicalClosure_eq
      right_inv := fun Y ↦ toSubmodule_injective <| by
        have hY_closed : IsClosed ((Y.toSubmodule.map f.toLinearMap : Submodule ℂ H) : Set H) :=
          map_closed Y
        have hsup_closed : IsClosed
            ((P.toSubmodule ⊔ Y.toSubmodule.map f.toLinearMap : Submodule ℂ H) : Set H) :=
          isClosed_sup_of_le_orthogonal hY_closed (by rintro _ ⟨y, _, rfl⟩; exact y.2.2)
        change ((P ⊔ ⟨Y.toSubmodule.map f.toLinearMap, hY_closed⟩).toSubmodule.comap
          f.toLinearMap) = Y.toSubmodule
        rw [toSubmodule_sup]
        change ((P.toSubmodule ⊔ Y.toSubmodule.map f.toLinearMap).topologicalClosure.comap
          f.toLinearMap) = Y.toSubmodule
        rw [hsup_closed.submodule_topologicalClosure_eq]
        ext y
        simp only [Submodule.mem_comap, Submodule.mem_sup, LinearIsometry.coe_toLinearMap]
        constructor
        · rintro ⟨p, hp, z, ⟨y', hy', hyz⟩, hpy⟩
          have hsub : f y - f y' ∈ P.toSubmoduleᗮ := P.toSubmoduleᗮ.sub_mem y.2.2 y'.2.2
          have hp_eq : p = f y - f y' := by
            have : p + z = f y := hpy
            rw [← hyz] at this
            exact eq_sub_of_add_eq this
          have hp0 : p = 0 :=
            Submodule.disjoint_def.mp P.toSubmodule.isCompl_orthogonal.disjoint p hp
              (hp_eq ▸ hsub)
          have heq_f : f y = f y' := by
            have : p + z = f y := hpy
            rw [hp0, zero_add, ← hyz] at this
            exact this.symm
          exact (f.injective heq_f) ▸ hy'
        · intro hy
          exact ⟨0, P.toSubmodule.zero_mem, f y, ⟨y, hy, rfl⟩, zero_add _⟩
      map_rel_iff' := by
        intro X₁ X₂
        constructor
        · intro h
          have h1 : P.toSubmodule ⊔ (X₁.1.toSubmodule.comap f.toLinearMap).map f.toLinearMap ≤
              P.toSubmodule ⊔ (X₂.1.toSubmodule.comap f.toLinearMap).map f.toLinearMap :=
            sup_le_sup_left (Submodule.map_mono h) P.toSubmodule
          rwa [hsup_recover X₁, hsup_recover X₂] at h1
        · intro h x hx
          exact h hx }

end HilbertOrder

section Mackey

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Mackey's theorem (`\label{P:HilbertSymmetric}`)**: in the lattice of closed subspaces of a
complex Hilbert space `H`, `(A, B)` is a dual modular pair `M*(A, B)` if and only if the algebraic
sum `A.toSubmodule ⊔ B.toSubmodule` is closed. -/
theorem isDualModularPair_iff_isClosed_sup (A B : ClosedSubmodule ℂ H) :
    IsDualModularPair A B ↔ IsClosed ((A.toSubmodule ⊔ B.toSubmodule : Submodule ℂ H) : Set H) := by
  constructor
  · intro hdm
    by_contra hnot
    have hsub : (A.toSubmodule ⊔ B.toSubmodule : Submodule ℂ H) < (A ⊔ B).toSubmodule := by
      refine lt_of_le_of_ne (Submodule.le_topologicalClosure _) fun heq ↦ hnot ?_
      rw [heq]
      exact (A ⊔ B).isClosed
    obtain ⟨x, hx_cl, hx_not⟩ := (IsConcreteLE.lt_iff_le_and_exists.mp hsub).2
    let Lx : Submodule ℂ H := Submodule.span ℂ {x}
    have _ : FiniteDimensional ℂ Lx := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton x)
    have hC_closed : IsClosed ((B.toSubmodule ⊔ Lx : Submodule ℂ H) : Set H) :=
      Submodule.isClosed_sup_finiteDimensional B.toSubmodule Lx B.isClosed
    let C : ClosedSubmodule ℂ H := ⟨B.toSubmodule ⊔ Lx, hC_closed⟩
    have hBC : B ≤ C := le_sup_left (α := Submodule ℂ H)
    have hxC : x ∈ C := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))
    have hx_AB : x ∈ A ⊔ B := hx_cl
    have hCA_le_B : C ⊓ A ≤ B := by
      intro z ⟨hzC, hzA⟩
      change z ∈ (B.toSubmodule ⊔ Lx : Submodule ℂ H) at hzC
      rw [Submodule.mem_sup] at hzC
      obtain ⟨b, hbB, y, hyL, rfl⟩ := hzC
      rw [Submodule.mem_span_singleton] at hyL
      obtain ⟨c, rfl⟩ := hyL
      by_cases hc : c = 0
      · simpa [hc] using hbB
      · exfalso
        apply hx_not
        have hc_inv : x = c⁻¹ • (b + c • x) - c⁻¹ • b := by
          simp [smul_add, smul_smul, inv_mul_cancel₀ hc]
        rw [hc_inv]
        exact (A.toSubmodule ⊔ B.toSubmodule).sub_mem
          (Submodule.mem_sup_left (A.smul_mem c⁻¹ hzA))
          (Submodule.mem_sup_right (B.smul_mem c⁻¹ hbB))
    have heq := hdm C hBC
    have hlhs : (C ⊓ A) ⊔ B = B := sup_eq_right.mpr hCA_le_B
    have hrhs : C ⊓ (A ⊔ B) = C := inf_eq_left.mpr <| by
      intro z hz
      change z ∈ (B.toSubmodule ⊔ Lx : Submodule ℂ H) at hz
      rw [Submodule.mem_sup] at hz
      obtain ⟨b, hbB, y, hyL, rfl⟩ := hz
      rw [Submodule.mem_span_singleton] at hyL
      obtain ⟨c, rfl⟩ := hyL
      exact (A ⊔ B).add_mem (le_sup_right (α := ClosedSubmodule ℂ H) hbB)
        ((A ⊔ B).smul_mem c hx_AB)
    rw [hlhs, hrhs] at heq
    have hxB : x ∈ B := heq ▸ hxC
    exact hx_not (Submodule.mem_sup_right hxB)
  · intro hclosed C hBC
    have hsup_eq : A ⊔ B = ⟨A.toSubmodule ⊔ B.toSubmodule, hclosed⟩ := by
      apply toSubmodule_injective
      change (A.toSubmodule ⊔ B.toSubmodule).topologicalClosure = A.toSubmodule ⊔ B.toSubmodule
      exact hclosed.submodule_topologicalClosure_eq
    apply le_antisymm
    · exact sup_le (le_inf inf_le_left (inf_le_right.trans le_sup_left))
        (le_inf hBC le_sup_right)
    · intro x ⟨hxC, hxAB⟩
      rw [hsup_eq] at hxAB
      change x ∈ (A.toSubmodule ⊔ B.toSubmodule : Submodule ℂ H) at hxAB
      rw [Submodule.mem_sup] at hxAB
      obtain ⟨a, haA, b, hbB, rfl⟩ := hxAB
      have haC : a ∈ C := by
        have := C.sub_mem hxC (hBC hbB)
        simpa [add_sub_cancel_right] using this
      have ha_CA : a ∈ C ⊓ A := ⟨haC, haA⟩
      exact (C ⊓ A ⊔ B).add_mem
        (le_sup_left (α := ClosedSubmodule ℂ H) ha_CA)
        (le_sup_right (α := ClosedSubmodule ℂ H) hbB)

variable [CompleteSpace H]

/-- Characterization of modular pairs `M(A, B)` in `ClosedSubmodule ℂ H`: `(A, B)` is modular iff
`Aᗮ + Bᗮ` is closed. -/
theorem isModularPair_iff_isClosed_sup_orthogonal (A B : ClosedSubmodule ℂ H) :
    IsModularPair A B ↔
      IsClosed ((Aᗮ.toSubmodule ⊔ Bᗮ.toSubmodule : Submodule ℂ H) : Set H) := by
  have hdual : IsModularPair A B ↔ IsDualModularPair Aᗮ Bᗮ := by
    constructor
    · intro hM C hBC
      have hC_le : Cᗮ ≤ B := by
        have h1 : Cᗮ ≤ Bᗮᗮ := orthogonal_le hBC
        rwa [orthogonal_orthogonal_eq] at h1
      have hstep := congrArg (fun K : ClosedSubmodule ℂ H ↦ Kᗮ) (hM Cᗮ hC_le)
      have h1 : ((Cᗮ ⊔ A) ⊓ B)ᗮ = (C ⊓ Aᗮ) ⊔ Bᗮ := by
        rw [← sup_orthogonal, ← inf_orthogonal, orthogonal_orthogonal_eq]
      have h2 : (Cᗮ ⊔ (A ⊓ B))ᗮ = C ⊓ (Aᗮ ⊔ Bᗮ) := by
        rw [← inf_orthogonal, ← sup_orthogonal, orthogonal_orthogonal_eq]
      rw [h1, h2] at hstep
      exact hstep
    · intro hdm C hCB
      have hBC : Bᗮ ≤ Cᗮ := orthogonal_le hCB
      have hstep := congrArg (fun K : ClosedSubmodule ℂ H ↦ Kᗮ) (hdm Cᗮ hBC)
      have h1 : ((Cᗮ ⊓ Aᗮ) ⊔ Bᗮ)ᗮ = (C ⊔ A) ⊓ B := by
        rw [← inf_orthogonal, ← sup_orthogonal, orthogonal_orthogonal_eq, orthogonal_orthogonal_eq,
          orthogonal_orthogonal_eq]
      have h2 : (Cᗮ ⊓ (Aᗮ ⊔ Bᗮ))ᗮ = C ⊔ (A ⊓ B) := by
        rw [← sup_orthogonal, ← inf_orthogonal, orthogonal_orthogonal_eq, orthogonal_orthogonal_eq,
          orthogonal_orthogonal_eq]
      rw [h1, h2] at hstep
      exact hstep
  rw [hdual]
  exact isDualModularPair_iff_isClosed_sup Aᗮ Bᗮ

/-- **Proposition (`\label{P:HilbertSymmetric}`)**: in `ClosedSubmodule ℂ H`, the transposition
`[A ⊓ B, A] → [B, A ⊔ B]` is bijective if and only if both `A + B` and `Aᗮ + Bᗮ` are closed. -/
theorem bijective_transpositionMap_iff (A B : ClosedSubmodule ℂ H) :
    Function.Bijective (sSupHom.transpositionMap A B) ↔
      IsClosed ((A.toSubmodule ⊔ B.toSubmodule : Submodule ℂ H) : Set H) ∧
        IsClosed ((Aᗮ.toSubmodule ⊔ Bᗮ.toSubmodule : Submodule ℂ H) : Set H) := by
  rw [bijective_transpositionMap_iff_isModularPair_and_isDualModularPair,
    isModularPair_iff_isClosed_sup_orthogonal B A,
    isDualModularPair_iff_isClosed_sup A B,
    sup_comm Bᗮ.toSubmodule Aᗮ.toSubmodule, and_comm]

variable (H) in
/-- Every Hilbert lattice `ClosedSubmodule ℂ H` is transposition-symmetric. -/
theorem isTranspositionSymmetric : IsTranspositionSymmetric (ClosedSubmodule ℂ H) := by
  intro A B
  rw [bijective_transpositionMap_iff, bijective_transpositionMap_iff,
    sup_comm A.toSubmodule B.toSubmodule, sup_comm Aᗮ.toSubmodule Bᗮ.toSubmodule]

end Mackey

section HilbertCounterexample

/-- The separable complex Hilbert space `ℓ²(ULift ℕ)` in universe `u` used for the
infinite-dimensional non-modularity counterexample (`\label{T:HilbertModel}`). -/
abbrev hilbertCounterexampleSpace : Type u := lp (fun _ : ULift.{u} ℕ ↦ ℂ) 2

/-- Standard orthonormal basis vector `e_k` in `lp (fun _ : ULift.{u} ℕ ↦ ℂ) 2`. -/
noncomputable def stdBasisVec (k : ℕ) : hilbertCounterexampleSpace.{u} :=
  lp.single 2 (ULift.up k) (1 : ℂ)

@[simp]
theorem stdBasisVec_apply (k j : ℕ) :
    (stdBasisVec.{u} k) (ULift.up j) = if j = k then 1 else 0 := by
  simp [stdBasisVec, lp.single_apply, Pi.single_apply]

/-- The generator `b_n = e_{2n} + (1 / (n + 1)) • e_{2n + 1}` of the closed subspace `B`. -/
noncomputable def twistedBasisVec (n : ℕ) : hilbertCounterexampleSpace.{u} :=
  stdBasisVec (2 * n) + ((1 : ℂ) / (n + 1 : ℂ)) • stdBasisVec (2 * n + 1)

@[simp]
theorem twistedBasisVec_apply_even (n m : ℕ) :
    (twistedBasisVec.{u} n) (ULift.up (2 * m)) = if m = n then 1 else 0 := by
  simp only [twistedBasisVec, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    stdBasisVec_apply, smul_eq_mul]
  have hne : 2 * m ≠ 2 * n + 1 := by omega
  simp [hne, show (2 * m = 2 * n) ↔ m = n by omega]

@[simp]
theorem twistedBasisVec_apply_odd (n m : ℕ) :
    (twistedBasisVec.{u} n) (ULift.up (2 * m + 1)) =
      if m = n then (1 : ℂ) / (n + 1 : ℂ) else 0 := by
  simp only [twistedBasisVec, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    stdBasisVec_apply, smul_eq_mul]
  have hne : 2 * m + 1 ≠ 2 * n := by omega
  simp only [hne, ↓reduceIte, zero_add]
  by_cases h : m = n
  · subst h; simp
  · have hne2 : 2 * m + 1 ≠ 2 * n + 1 := by omega
    simp [h]

/-- The closed subspace `A = closure(span {e_{2n} | n : ℕ})`. -/
noncomputable def hilbertSubspaceA : ClosedSubmodule ℂ hilbertCounterexampleSpace.{u} :=
  (Submodule.span ℂ (Set.range fun n : ℕ ↦ stdBasisVec.{u} (2 * n))).closure

/-- The closed subspace `B = closure(span {b_n | n : ℕ})`. -/
noncomputable def hilbertSubspaceB : ClosedSubmodule ℂ hilbertCounterexampleSpace.{u} :=
  (Submodule.span ℂ (Set.range fun n : ℕ ↦ twistedBasisVec.{u} n)).closure

/-- Coordinate function of the limit vector `v = ∑' n, (1 / (n + 1)) • e_{2n + 1}`. -/
noncomputable def counterexampleSeq (k : ULift.{u} ℕ) : ℂ :=
  if k.down % 2 = 1 then (1 : ℂ) / ((k.down / 2 : ℕ) + 1 : ℂ) else 0

theorem memℓp_counterexampleSeq :
    Memℓp counterexampleSeq.{u} (2 : ℝ≥0∞) := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hsum_nat : Summable fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
    have h2 : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2 :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h2
  have hsum_odd : Summable fun n : ℕ ↦
      ‖counterexampleSeq.{u} (ULift.up (2 * n + 1))‖ ^ (2 : ℝ≥0∞).toReal := by
    refine hsum_nat.congr fun n ↦ ?_
    have hmod : (2 * n + 1) % 2 = 1 := by omega
    have hdiv : (2 * n + 1) / 2 = n := by omega
    simp only [counterexampleSeq, hmod, ↓reduceIte, hdiv, one_div, norm_inv,
      ENNReal.toReal_ofNat]
    have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    rw [show ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 by
      rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_of_nonneg hpos]]
    rw [Real.rpow_two, inv_pow]
  have hinj : Function.Injective (fun m : ULift.{u} ℕ ↦ ULift.up.{u} (2 * m.down + 1)) := by
    intro a b hab
    have hdown := congrArg ULift.down hab
    dsimp only at hdown
    exact ULift.ext (by omega)
  have hsum_odd' : Summable fun m : ULift.{u} ℕ ↦
      ‖counterexampleSeq.{u} (ULift.up (2 * m.down + 1))‖ ^ (2 : ℝ≥0∞).toReal :=
    (Equiv.ulift.summable_iff).mpr hsum_odd
  rw [← hinj.summable_iff (f := fun i : ULift.{u} ℕ ↦
      ‖counterexampleSeq.{u} i‖ ^ (2 : ℝ≥0∞).toReal)]
  · exact hsum_odd'
  · intro ⟨k⟩ hk
    have hmod : k % 2 ≠ 1 := by
      intro h1
      apply hk
      refine ⟨ULift.up (k / 2), ?_⟩
      change ULift.up (2 * (k / 2) + 1) = ULift.up k
      exact congrArg ULift.up (by omega)
    simp [counterexampleSeq, hmod]

/-- The explicit limit vector `v = ∑' n, (1 / (n + 1)) • e_{2n + 1}` lying in `A ⊔ B` but outside
`A + B`. -/
noncomputable def counterexampleVec : hilbertCounterexampleSpace.{u} :=
  ⟨counterexampleSeq.{u}, memℓp_counterexampleSeq.{u}⟩

@[simp]
theorem counterexampleVec_apply (k : ℕ) :
    counterexampleVec.{u} (ULift.up k) =
      if k % 2 = 1 then (1 : ℂ) / ((k / 2 : ℕ) + 1 : ℂ) else 0 := rfl

/-- `counterexampleVec` belongs to the closed join `hilbertSubspaceA ⊔ hilbertSubspaceB`. -/
theorem counterexampleVec_mem_sup :
    counterexampleVec.{u} ∈ hilbertSubspaceA.{u} ⊔ hilbertSubspaceB.{u} := by
  rw [mem_sup, Metric.mem_closure_iff]
  intro ε hε
  have hhas : HasSum (fun k : ULift.{u} ℕ ↦
      lp.single 2 k (counterexampleVec.{u} k : ℂ)) counterexampleVec.{u} :=
    lp.hasSum_single ENNReal.ofNat_ne_top counterexampleVec.{u}
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hhas
  obtain ⟨S, hS⟩ := hhas ε hε
  let N : ℕ := (S.sup ULift.down) / 2 + 1
  let s : Finset (ULift.{u} ℕ) := (Finset.range (2 * N)).image ULift.up
  have hSs : S ⊆ s := by
    intro ⟨k⟩ hkS
    refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, rfl⟩
    have hle : k ≤ S.sup ULift.down := Finset.le_sup (f := ULift.down) hkS
    omega
  have hdist := hS s hSs
  rw [dist_comm] at hdist
  refine ⟨∑ k ∈ s, lp.single 2 k (counterexampleVec.{u} k : ℂ), ?_, hdist⟩
  change (∑ k ∈ s, lp.single 2 k (counterexampleVec.{u} k : ℂ)) ∈
    (hilbertSubspaceA.{u}.toSubmodule ⊔ hilbertSubspaceB.{u}.toSubmodule :
      Submodule ℂ hilbertCounterexampleSpace.{u})
  refine Submodule.sum_mem _ fun ⟨k⟩ _ ↦ ?_
  by_cases hk : k % 2 = 1
  · let n := k / 2
    have hk_eq : k = 2 * n + 1 := by omega
    have hval : counterexampleVec.{u} (ULift.up k) = (1 : ℂ) / (n + 1 : ℂ) := by
      simp [counterexampleVec_apply, hk, n]
    have hterm : lp.single 2 (ULift.up k) (counterexampleVec.{u} (ULift.up k) : ℂ) =
        twistedBasisVec.{u} n - stdBasisVec.{u} (2 * n) := by
      ext ⟨j⟩
      simp only [lp.single_apply, Pi.single_apply, hval, twistedBasisVec, stdBasisVec,
        lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_add, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul]
      by_cases hj : j = k
      · subst hj
        have h2 : (ULift.up.{u} j = ULift.up (2 * n)) ↔ False := by simp [hk_eq]
        have h3 : (ULift.up.{u} j = ULift.up (2 * n + 1)) ↔ True := by simp [hk_eq]
        simp [h2, h3]
      · have hj1 : (ULift.up.{u} j = ULift.up k) ↔ False := by simp [hj]
        have hj2 : (ULift.up.{u} j = ULift.up (2 * n + 1)) ↔ False := by
          simp [show j ≠ 2 * n + 1 by omega]
        by_cases hj3 : j = 2 * n
        · subst hj3
          simp [hj1, hj2]
        · have hj3' : (ULift.up.{u} j = ULift.up (2 * n)) ↔ False := by simp [hj3]
          simp [hj1, hj2, hj3']
    rw [hterm]
    refine (hilbertSubspaceA.{u}.toSubmodule ⊔ hilbertSubspaceB.{u}.toSubmodule).sub_mem ?_ ?_
    · refine Submodule.mem_sup_right ?_
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
    · refine Submodule.mem_sup_left ?_
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
  · have hval : counterexampleVec.{u} (ULift.up k) = 0 := by
      simp [counterexampleVec_apply, hk]
    rw [hval, lp.single_zero]
    exact Submodule.zero_mem _

/-- Every vector `a ∈ hilbertSubspaceA` vanishes at all odd coordinates `2 * n + 1`. -/
theorem mem_hilbertSubspaceA_apply_odd {a : hilbertCounterexampleSpace.{u}}
    (ha : a ∈ hilbertSubspaceA.{u}) (n : ℕ) : a (ULift.up (2 * n + 1)) = 0 := by
  let φ : hilbertCounterexampleSpace.{u} →L[ℂ] ℂ :=
    lp.evalCLM ℂ (fun _ : ULift.{u} ℕ ↦ ℂ) 2 (ULift.up (2 * n + 1))
  have hker : hilbertSubspaceA.{u}.toSubmodule ≤ LinearMap.ker φ.toLinearMap := by
    refine Submodule.topologicalClosure_minimal
      (M := hilbertCounterexampleSpace.{u}) (R := ℂ) _ ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨m, rfl⟩
      change φ (stdBasisVec (2 * m)) = 0
      simp [φ, lp.evalCLM, stdBasisVec_apply, show 2 * n + 1 ≠ 2 * m by omega]
    · have hker_eq : (LinearMap.ker φ.toLinearMap : Set hilbertCounterexampleSpace.{u}) =
          φ ⁻¹' ({0} : Set ℂ) := rfl
      rw [hker_eq]
      exact (isClosed_singleton (x := (0 : ℂ))).preimage φ.continuous
  exact hker ha

/-- Orthogonal expansion of elements in `hilbertSubspaceB`: for every `b ∈ hilbertSubspaceB` and
`n : ℕ`, `b (ULift.up (2 * n + 1)) = (1 / (n + 1 : ℂ)) * b (ULift.up (2 * n))`. -/
theorem mem_hilbertSubspaceB_ratio {b : hilbertCounterexampleSpace.{u}}
    (hb : b ∈ hilbertSubspaceB.{u}) (n : ℕ) :
    b (ULift.up (2 * n + 1)) = ((1 : ℂ) / (n + 1 : ℂ)) * b (ULift.up (2 * n)) := by
  let ψ : hilbertCounterexampleSpace.{u} →L[ℂ] ℂ :=
    lp.evalCLM ℂ (fun _ : ULift.{u} ℕ ↦ ℂ) 2 (ULift.up (2 * n + 1)) -
      ((1 : ℂ) / (n + 1 : ℂ)) • lp.evalCLM ℂ (fun _ : ULift.{u} ℕ ↦ ℂ) 2 (ULift.up (2 * n))
  have hker : hilbertSubspaceB.{u}.toSubmodule ≤ LinearMap.ker ψ.toLinearMap := by
    refine Submodule.topologicalClosure_minimal
      (M := hilbertCounterexampleSpace.{u}) (R := ℂ) _ ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨m, rfl⟩
      change (twistedBasisVec.{u} m) (ULift.up (2 * n + 1)) -
        ((1 : ℂ) / (n + 1 : ℂ)) * (twistedBasisVec.{u} m) (ULift.up (2 * n)) = 0
      rw [twistedBasisVec_apply_odd, twistedBasisVec_apply_even]
      by_cases h : n = m
      · subst h; simp
      · simp [h]
    · have hker_eq : (LinearMap.ker ψ.toLinearMap : Set hilbertCounterexampleSpace.{u}) =
          ψ ⁻¹' ({0} : Set ℂ) := rfl
      rw [hker_eq]
      exact (isClosed_singleton (x := (0 : ℂ))).preimage ψ.continuous
  exact sub_eq_zero.mp (hker hb)

/-- `counterexampleVec` does not lie in the algebraic sum `A + B`. -/
theorem counterexampleVec_notMem_sup :
    counterexampleVec.{u} ∉
      (hilbertSubspaceA.{u}.toSubmodule ⊔ hilbertSubspaceB.{u}.toSubmodule :
        Submodule ℂ hilbertCounterexampleSpace.{u}) := by
  intro hv
  rw [Submodule.mem_sup] at hv
  obtain ⟨a, ha, b, hb, hab⟩ := hv
  have hcoord : ∀ n : ℕ, b (ULift.up (2 * n)) = 1 := fun n ↦ by
    have hodd : counterexampleVec.{u} (ULift.up (2 * n + 1)) =
        a (ULift.up (2 * n + 1)) + b (ULift.up (2 * n + 1)) := by
      rw [← hab]; rfl
    rw [mem_hilbertSubspaceA_apply_odd ha n, zero_add, mem_hilbertSubspaceB_ratio hb n] at hodd
    have hmod : (2 * n + 1) % 2 = 1 := by omega
    have hdiv : (2 * n + 1) / 2 = n := by omega
    simp only [counterexampleVec_apply, hmod, ↓reduceIte, hdiv] at hodd
    have hn0 : (n + 1 : ℂ) ≠ 0 := by
      have : (n + 1 : ℝ) ≠ 0 := by positivity
      exact_mod_cast this
    have hmul := congrArg (fun z : ℂ ↦ (n + 1 : ℂ) * z) hodd
    change (n + 1 : ℂ) * ((1 : ℂ) / (n + 1 : ℂ)) =
      (n + 1 : ℂ) * (((1 : ℂ) / (n + 1 : ℂ)) * b (ULift.up (2 * n))) at hmul
    rw [mul_one_div_cancel hn0, ← mul_assoc, mul_one_div_cancel hn0, one_mul] at hmul
    exact hmul.symm
  have hb_lp : Summable fun k : ULift.{u} ℕ ↦ ‖b k‖ ^ (2 : ℝ) := by
    simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp b)
  have hinj : Function.Injective (fun n : ℕ ↦ ULift.up.{u} (2 * n)) := fun m n h ↦ by
    have hdown := congrArg ULift.down h
    dsimp only at hdown
    omega
  have hsum_even : Summable fun n : ℕ ↦ ‖b (ULift.up.{u} (2 * n))‖ ^ (2 : ℝ) :=
    hb_lp.comp_injective hinj
  have hconst : Summable fun _ : ℕ ↦ (1 : ℝ) := by
    refine hsum_even.congr fun n ↦ ?_
    simp [hcoord n]
  have _ : Finite ℕ := Finite.of_summable_const (by norm_num : (0 : ℝ) < 1) hconst
  exact not_finite (α := ℕ)

/-- `hilbertSubspaceA + hilbertSubspaceB` is not closed in `lp (fun _ : ULift.{u} ℕ ↦ ℂ) 2`. -/
theorem not_isClosed_sup_hilbertSubspace :
    ¬ IsClosed ((hilbertSubspaceA.{u}.toSubmodule ⊔ hilbertSubspaceB.{u}.toSubmodule :
      Submodule ℂ hilbertCounterexampleSpace.{u}) : Set hilbertCounterexampleSpace.{u}) := by
  intro hclosed
  have hcl : (hilbertSubspaceA.{u} ⊔ hilbertSubspaceB.{u}).toSubmodule =
      hilbertSubspaceA.{u}.toSubmodule ⊔ hilbertSubspaceB.{u}.toSubmodule :=
    hclosed.submodule_topologicalClosure_eq
  have hv_mem := counterexampleVec_mem_sup.{u}
  rw [← mem_toSubmodule_iff, hcl] at hv_mem
  exact counterexampleVec_notMem_sup.{u} hv_mem

/-- `(hilbertSubspaceA, hilbertSubspaceB)` is not a dual modular pair. -/
theorem not_isDualModularPair_hilbertSubspace :
    ¬ IsDualModularPair hilbertSubspaceA.{u} hilbertSubspaceB.{u} := by
  rw [isDualModularPair_iff_isClosed_sup]
  exact not_isClosed_sup_hilbertSubspace.{u}

/-- The transposition `[A ⊓ B, A] → [B, A ⊔ B]` is not bijective on
`(hilbertSubspaceA, hilbertSubspaceB)`. -/
theorem not_bijective_transpositionMap_hilbertSubspace :
    ¬ Function.Bijective
      (sSupHom.transpositionMap hilbertSubspaceA.{u} hilbertSubspaceB.{u}) := by
  rw [bijective_transpositionMap_iff]
  exact fun ⟨hclosed, _⟩ ↦ not_isClosed_sup_hilbertSubspace.{u} hclosed

/-- **Theorem (`\label{T:HilbertModel}`)**: the Hilbert lattice
`ClosedSubmodule ℂ (lp (fun _ : ULift.{u} ℕ ↦ ℂ) 2)` is not modular (while remaining
transposition-symmetric). -/
theorem not_isModularLattice_lp :
    ¬ IsModularLattice (ClosedSubmodule ℂ hilbertCounterexampleSpace.{u}) := by
  rw [isModularLattice_iff_forall_bijective_transpositionMap]
  push Not
  exact ⟨hilbertSubspaceA.{u}, hilbertSubspaceB.{u}, not_bijective_transpositionMap_hilbertSubspace⟩

end HilbertCounterexample

end ClosedSubmodule

end Papers.arxiv_2609_06428

