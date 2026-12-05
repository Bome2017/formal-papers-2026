module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hridoyananda Saikia, "Choquet-Type
   Relations and a State Space Level Amendment of Arveson's Hyperrigidity Conjecture",
   arXiv:2608.17868, https://arxiv.org/abs/2608.17868. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.PureState
public import PaperLib.Analysis.OperatorSpace.CompletelyPositive
public import PaperLib.Analysis.OperatorSpace.OperatorSystem
public import Mathlib.Analysis.Convex.Extreme
public import TauCeti.Analysis.CStarAlgebra.State.Space

import PaperLib.Analysis.CStarAlgebra.Stinespring
import PaperLib.Analysis.OperatorSpace.KadisonSchwarz
import PaperLib.Analysis.VonNeumannAlgebra.ProjectionGeneration
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# State Representations, Extension Properties, and the Dilation Order

This module formalizes Section 2 (Preliminaries: state representations, unique extension property,
unique tight extension property, boundary representations, and the dilation order) of Hridoyananda
Saikia, "Choquet-Type Relations and a State Space Level Amendment of Arveson's Hyperrigidity
Conjecture" (`arXiv:2608.17868`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_17868.gnsSpace`, `Papers.arxiv_2608_17868.gnsRep`,
  `Papers.arxiv_2608_17868.gnsVec`, `Papers.arxiv_2608_17868.vectorFunctional`,
  `Papers.arxiv_2608_17868.vectorFunctional_mem_stateSpace`: GNS representation helpers and
  UCP-induced vector functionals on unital complex $C^*$-algebras.
- `Papers.arxiv_2608_17868.IsStateRep`, `Papers.arxiv_2608_17868.HasUEP`,
  `Papers.arxiv_2608_17868.HasUTEP`, `Papers.arxiv_2608_17868.IsBoundaryRep`,
  `Papers.arxiv_2608_17868.hasUTEP_iff_hasUEP_of_isIrreducible`,
  `Papers.arxiv_2608_17868.IsStateRep.exists_isometry_intertwining`: state representations,
  unique extension property (UEP), unique tight extension property (UTEP), boundary
  representations, and isometric embedding of the GNS representation into any state representation.
- `Papers.arxiv_2608_17868.DilationLe`, `Papers.arxiv_2608_17868.IsMaximal`,
  `Papers.arxiv_2608_17868.dilationLe_iff_forall_isStateRep`,
  `Papers.arxiv_2608_17868.dilationLe_iff_exists_isStateRep`,
  `Papers.arxiv_2608_17868.dilationLe_refl`, `Papers.arxiv_2608_17868.dilationLe_trans`,
  `Papers.arxiv_2608_17868.dilationLe_antisymm`,
  `Papers.arxiv_2608_17868.eq_rep_of_ucp_eq_on_cstarClosure_eq_top`,
  `Papers.arxiv_2608_17868.isMaximal_dilationLe_iff_hasUEP`: representation-independence and
  partial-order properties of the dilation order $\preceq_{\mathrm{D}}$, together with the
  characterization of $\preceq_{\mathrm{D}}$-maximal states via UEP of their GNS representations.
- `Papers.arxiv_2608_17868.exists_toeplitzFinTwo_boundaryRep_witness`: concrete non-vacuity
  witness on the $2 \times 2$ Toeplitz operator subsystem inside $M_2(\mathbb{C})$.

## Source correspondence

- `main.tex`:
  - State representations and GNS helpers: `gnsSpace`, `gnsRep`, `gnsVec`, `vectorFunctional`,
    `IsStateRep`, `IsStateRep.exists_isometry_intertwining`.
  - Unique extension property (UEP), unique tight extension property (UTEP), and boundary
    representations: `HasUEP`, `HasUTEP`, `IsBoundaryRep`, `HasUEP.hasUTEP`,
    `hasUTEP_iff_hasUEP_of_isIrreducible`.
  - Proposition 2.1: `dilationLe_iff_forall_isStateRep`,
    `dilationLe_iff_exists_isStateRep`.
  - Dilation order and partial order properties: `DilationLe`, `IsMaximal`, `dilationLe_refl`,
    `dilationLe_trans`, `dilationLe_antisymm`.
  - Theorem 2.3: `eq_rep_of_ucp_eq_on_cstarClosure_eq_top`,
    `isMaximal_dilationLe_iff_hasUEP`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder InnerProductSpace

namespace Papers.arxiv_2608_17868

/-! ### GNS and Vector State Helpers -/

section GNSHelpers

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The GNS Hilbert space associated with a state `φ ∈ TauCeti.stateSpace A`. -/
abbrev gnsSpace (φ : WeakDual ℂ A) (hφ : φ ∈ TauCeti.stateSpace A) :=
  (TauCeti.stateToPositiveLinearMap φ hφ).GNS

/-- The canonical unital $\star$-representation on `gnsSpace φ hφ` associated with a state
`φ ∈ TauCeti.stateSpace A`. -/
noncomputable def gnsRep (φ : WeakDual ℂ A) (hφ : φ ∈ TauCeti.stateSpace A) :
    A →⋆ₐ[ℂ] (gnsSpace φ hφ →L[ℂ] gnsSpace φ hφ) :=
  (TauCeti.stateToPositiveLinearMap φ hφ).gnsStarAlgHom

/-- Definitional unfolding of `gnsRep`. -/
theorem gnsRep_def (φ : WeakDual ℂ A) (hφ : φ ∈ TauCeti.stateSpace A) :
    gnsRep φ hφ = (TauCeti.stateToPositiveLinearMap φ hφ).gnsStarAlgHom := rfl

/-- Evaluation of `gnsRep φ hφ` at an algebra element `a`. -/
@[grind =]
theorem gnsRep_apply (φ : WeakDual ℂ A) (hφ : φ ∈ TauCeti.stateSpace A) (a : A) :
    gnsRep φ hφ a = (TauCeti.stateToPositiveLinearMap φ hφ).gnsNonUnitalStarAlgHom a := rfl

/-- The canonical cyclic unit vector in `gnsSpace φ hφ` associated with a state
`φ ∈ TauCeti.stateSpace A`. -/
noncomputable def gnsVec (φ : WeakDual ℂ A) (hφ : φ ∈ TauCeti.stateSpace A) : gnsSpace φ hφ :=
  (TauCeti.stateToPositiveLinearMap φ hφ).gnsVector

/-- Definitional unfolding of `gnsVec`. -/
theorem gnsVec_def (φ : WeakDual ℂ A) (hφ : φ ∈ TauCeti.stateSpace A) :
    gnsVec φ hφ = (TauCeti.stateToPositiveLinearMap φ hφ).gnsVector := rfl

/-- The canonical GNS vector `gnsVec φ hφ` of a state has norm `1`. -/
@[simp]
theorem norm_gnsVec (φ : WeakDual ℂ A) (hφ : φ ∈ TauCeti.stateSpace A) :
    ‖gnsVec φ hφ‖ = 1 :=
  (TauCeti.stateToPositiveLinearMap φ hφ).norm_gnsVector (TauCeti.map_one_of_mem_stateSpace hφ)

/-- The vector functional of `(gnsRep φ hφ, gnsVec φ hφ)` recovers `φ`. -/
@[simp]
theorem inner_gnsVec_gnsRep (φ : WeakDual ℂ A) (hφ : φ ∈ TauCeti.stateSpace A) (a : A) :
    ⟪gnsVec φ hφ, gnsRep φ hφ a (gnsVec φ hφ)⟫_ℂ = φ a := by
  simp [gnsRep_apply, gnsVec_def]

/-- The orbit of `gnsVec φ hφ` under `gnsRep φ hφ` is dense in `gnsSpace φ hφ`. -/
theorem denseRange_gnsRep_gnsVec (φ : WeakDual ℂ A) (hφ : φ ∈ TauCeti.stateSpace A) :
    DenseRange (fun a : A ↦ gnsRep φ hφ a (gnsVec φ hφ)) :=
  (TauCeti.stateToPositiveLinearMap φ hφ).denseRange_gnsStarAlgHom_gnsVector

end GNSHelpers

section VectorFunctional

variable {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The weak-$\ast$ continuous linear functional `a ↦ ⟪ξ, Φ a ξ⟫_ℂ` induced by a completely
positive map `Φ : A →CP (H →L[ℂ] H)` and a vector `ξ : H`. -/
noncomputable def vectorFunctional (Φ : A →CP (H →L[ℂ] H)) (ξ : H) : WeakDual ℂ A :=
  StrongDual.toWeakDual
    ((innerSL ℂ ξ).comp ((ContinuousLinearMap.apply ℂ H ξ).comp Φ.toContinuousLinearMap))

/-- Definitional unfolding of `vectorFunctional`. -/
theorem vectorFunctional_def (Φ : A →CP (H →L[ℂ] H)) (ξ : H) :
    vectorFunctional Φ ξ = StrongDual.toWeakDual
      ((innerSL ℂ ξ).comp ((ContinuousLinearMap.apply ℂ H ξ).comp Φ.toContinuousLinearMap)) := rfl

/-- Pointwise evaluation formula for `vectorFunctional`. -/
@[simp, grind =]
theorem vectorFunctional_apply (Φ : A →CP (H →L[ℂ] H)) (ξ : H) (a : A) :
    vectorFunctional Φ ξ a = ⟪ξ, Φ a ξ⟫_ℂ := rfl

/-- When `Φ` is unital (`Φ 1 = 1`) and `ξ` is a unit vector (`‖ξ‖ = 1`), `vectorFunctional Φ ξ`
belongs to `TauCeti.stateSpace A`. -/
theorem vectorFunctional_mem_stateSpace (Φ : A →CP (H →L[ℂ] H)) (ξ : H)
    (hΦ1 : Φ 1 = 1) (hξ : ‖ξ‖ = 1) :
    vectorFunctional Φ ξ ∈ TauCeti.stateSpace A := by
  rw [TauCeti.mem_stateSpace_iff_map_one]
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · rw [vectorFunctional_apply]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (map_nonneg Φ ha)).inner_nonneg_right ξ
  · rw [vectorFunctional_apply, hΦ1, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hξ]
    simp

end VectorFunctional

/-! ### State Representations, UEP, UTEP, and Boundary Representations -/

section StateRepDefs

variable {A H : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A triple `(π, H, ξ)` is a representation of a functional `φ : WeakDual ℂ A` if `ξ` is a unit
vector and `⟪ξ, π a ξ⟫_ℂ = φ a` for all `a : A`. -/
def IsStateRep (φ : WeakDual ℂ A) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) : Prop :=
  ‖ξ‖ = 1 ∧ ∀ a : A, ⟪ξ, π a ξ⟫_ℂ = φ a

/-- Definitional unfolding of `IsStateRep`. -/
theorem isStateRep_def (φ : WeakDual ℂ A) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) :
    IsStateRep φ π ξ = (‖ξ‖ = 1 ∧ ∀ a : A, ⟪ξ, π a ξ⟫_ℂ = φ a) := rfl

/-- Equivalence characterization of `IsStateRep`. -/
@[simp, grind =]
theorem isStateRep_iff {φ : WeakDual ℂ A} {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {ξ : H} :
    IsStateRep φ π ξ ↔ ‖ξ‖ = 1 ∧ ∀ a : A, ⟪ξ, π a ξ⟫_ℂ = φ a := Iff.rfl

end StateRepDefs

section RepProperties

variable {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The GNS triple `(gnsRep φ hφ, gnsSpace φ hφ, gnsVec φ hφ)` is a representation of `φ`. -/
theorem isStateRep_gns (φ : WeakDual ℂ A) (hφ : φ ∈ TauCeti.stateSpace A) :
    IsStateRep φ (gnsRep φ hφ) (gnsVec φ hφ) :=
  ⟨norm_gnsVec φ hφ, inner_gnsVec_gnsRep φ hφ⟩

/-- A unital $\star$-representation `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)` has the **unique extension
property (UEP)** with respect to an operator subsystem `S : OperatorSubsystem A` if every UCP map
`Φ : A →CP (H →L[ℂ] H)` agreeing with `π` on `S` equals `π` on all of `A`. -/
def HasUEP (S : OperatorSubsystem A) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) : Prop :=
  ∀ Φ : A →CP (H →L[ℂ] H), Φ 1 = 1 → (∀ s ∈ S, Φ s = π s) → ∀ a : A, Φ a = π a

/-- Definitional unfolding of `HasUEP`. -/
theorem hasUEP_def (S : OperatorSubsystem A) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    HasUEP S π =
      (∀ Φ : A →CP (H →L[ℂ] H), Φ 1 = 1 → (∀ s ∈ S, Φ s = π s) → ∀ a : A, Φ a = π a) := rfl

/-- Equivalence characterization of `HasUEP`. -/
@[simp, grind =]
theorem hasUEP_iff {S : OperatorSubsystem A} {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} :
    HasUEP S π ↔
      ∀ Φ : A →CP (H →L[ℂ] H), Φ 1 = 1 → (∀ s ∈ S, Φ s = π s) → ∀ a : A, Φ a = π a := Iff.rfl

/-- A unital $\star$-representation `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)` has the **unique tight extension
property (UTEP)** with respect to `S : OperatorSubsystem A` if every UCP map
`Φ : A →CP (H →L[ℂ] H)` taking values in the generated von Neumann algebra
`π.toNonUnitalStarAlgHom.vonNeumannAlgebra` and agreeing with `π` on `S` equals `π` on `A`. -/
def HasUTEP (S : OperatorSubsystem A) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) : Prop :=
  ∀ Φ : A →CP (H →L[ℂ] H), Φ 1 = 1 →
    (∀ a : A, Φ a ∈ π.toNonUnitalStarAlgHom.vonNeumannAlgebra) →
    (∀ s ∈ S, Φ s = π s) → ∀ a : A, Φ a = π a

/-- Definitional unfolding of `HasUTEP`. -/
theorem hasUTEP_def (S : OperatorSubsystem A) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    HasUTEP S π =
      (∀ Φ : A →CP (H →L[ℂ] H), Φ 1 = 1 →
        (∀ a : A, Φ a ∈ π.toNonUnitalStarAlgHom.vonNeumannAlgebra) →
        (∀ s ∈ S, Φ s = π s) → ∀ a : A, Φ a = π a) := rfl

/-- Equivalence characterization of `HasUTEP`. -/
@[simp, grind =]
theorem hasUTEP_iff {S : OperatorSubsystem A} {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} :
    HasUTEP S π ↔
      ∀ Φ : A →CP (H →L[ℂ] H), Φ 1 = 1 →
        (∀ a : A, Φ a ∈ π.toNonUnitalStarAlgHom.vonNeumannAlgebra) →
        (∀ s ∈ S, Φ s = π s) → ∀ a : A, Φ a = π a := Iff.rfl

/-- The unique extension property implies the unique tight extension property. -/
theorem HasUEP.hasUTEP {S : OperatorSubsystem A} {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (h : HasUEP S π) :
    HasUTEP S π :=
  fun Φ h1 _ hS ↦ h Φ h1 hS

/-- For an irreducible unital $\star$-representation, the unique tight extension property is
equivalent to the unique extension property because the generated von Neumann algebra is `⊤`. -/
theorem hasUTEP_iff_hasUEP_of_isIrreducible {S : OperatorSubsystem A}
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : π.IsIrreducible) :
    HasUTEP S π ↔ HasUEP S π := by
  refine ⟨fun hutep Φ h1 hS ↦ hutep Φ h1 (fun a ↦ ?_) hS, fun huep ↦ huep.hasUTEP⟩
  have htop : π.toNonUnitalStarAlgHom.vonNeumannAlgebra = ⊤ := by
    rw [NonUnitalStarAlgHom.vonNeumannAlgebra_def]
    simpa using VonNeumannAlgebra.adjoin_range_eq_top_of_isIrreducible π hπ
  rw [← SetLike.mem_coe, htop, VonNeumannAlgebra.coe_top]
  exact Set.mem_univ (Φ a)

/-- A unital $\star$-representation `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)` is a **boundary representation**
for `S : OperatorSubsystem A` if it is irreducible and has the unique extension property with
respect to `S`. -/
def IsBoundaryRep (S : OperatorSubsystem A) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) : Prop :=
  π.IsIrreducible ∧ HasUEP S π

/-- Definitional unfolding of `IsBoundaryRep`. -/
theorem isBoundaryRep_def (S : OperatorSubsystem A) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    IsBoundaryRep S π = (π.IsIrreducible ∧ HasUEP S π) := rfl

/-- Equivalence characterization of `IsBoundaryRep`. -/
@[simp, grind =]
theorem isBoundaryRep_iff {S : OperatorSubsystem A} {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} :
    IsBoundaryRep S π ↔ π.IsIrreducible ∧ HasUEP S π := Iff.rfl

end RepProperties

section GNSIsometry

private lemma exists_gns_isometry_intertwining
    {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ω : A →ₚ[ℂ] ℂ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (hω : ∀ a : A, ⟪ξ, π a ξ⟫_ℂ = ω a) :
    ∃ V : ω.GNS →L[ℂ] H,
      V.adjoint.comp V = 1 ∧
      V ω.gnsVector = ξ ∧
      (∀ a : A, V.comp (ω.gnsStarAlgHom a) = (π a).comp V) ∧
      (∀ a : A, V.adjoint.comp ((π a).comp V) = ω.gnsStarAlgHom a) ∧
      (∀ a : A, (V.comp V.adjoint).comp (π a) = (π a).comp (V.comp V.adjoint)) := by
  let orb : Submodule ℂ H :=
    { carrier := Set.range (fun a : A ↦ π a ξ)
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by simp⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by rintro c _ ⟨a, rfl⟩; exact ⟨c • a, by simp⟩ }
  let K : Submodule ℂ H := orb.topologicalClosure
  have hK_closed : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have hK_inv : ∀ (a : A) (η : H), η ∈ K → π a η ∈ K := fun a η hη ↦
    (Submodule.topologicalClosure_minimal (s := orb) (t := K.comap (π a : H →ₗ[ℂ] H))
      (by
        rintro _ ⟨b, rfl⟩
        exact Submodule.le_topologicalClosure _ ⟨a * b, by simp [mul_apply_eq_comp]⟩)
      (hK_closed.preimage (π a).continuous)) hη
  let πK_op : A → K →L[ℂ] K := fun a ↦
    LinearMap.mkContinuous
      { toFun := fun η ↦ ⟨π a η.1, hK_inv a η.1 η.2⟩
        map_add' := fun η₁ η₂ ↦ Subtype.ext (map_add (π a) η₁.1 η₂.1)
        map_smul' := fun c η ↦ Subtype.ext (map_smul (π a) c η.1) }
      ‖π a‖ fun η ↦ (π a).le_opNorm η.1
  have hπK_op_apply : ∀ (a : A) (η : K), ((πK_op a η : K) : H) = π a η.1 := fun _ _ ↦ rfl
  let πK : A →⋆ₐ[ℂ] (K →L[ℂ] K) :=
    { toFun := πK_op
      map_one' := ContinuousLinearMap.ext fun η ↦ Subtype.ext (by simp [hπK_op_apply])
      map_mul' := fun a b ↦ ContinuousLinearMap.ext fun η ↦ Subtype.ext (by
        simp [hπK_op_apply, mul_apply_eq_comp])
      map_zero' := ContinuousLinearMap.ext fun η ↦ Subtype.ext (by simp [hπK_op_apply])
      map_add' := fun a b ↦ ContinuousLinearMap.ext fun η ↦ Subtype.ext (by
        simp [hπK_op_apply])
      commutes' := fun c ↦ ContinuousLinearMap.ext fun η ↦ Subtype.ext (by
        simp [hπK_op_apply, Algebra.algebraMap_eq_smul_one])
      map_star' := fun a ↦ by
        rw [ContinuousLinearMap.star_eq_adjoint]
        refine (ContinuousLinearMap.eq_adjoint_iff (πK_op (star a)) (πK_op a)).mpr fun η₁ η₂ ↦ ?_
        change ⟪π (star a) (η₁ : H), (η₂ : H)⟫_ℂ = ⟪(η₁ : H), π a (η₂ : H)⟫_ℂ
        rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left] }
  let ξK : K := ⟨ξ, Submodule.le_topologicalClosure _ ⟨1, by simp⟩⟩
  have hcycK : DenseRange (fun a : A ↦ πK a ξK) := by
    intro η
    have himg : (Subtype.val '' Set.range fun a : A ↦ πK a ξK) = (orb : Set H) := by
      ext x
      simp only [Set.mem_image, Set.mem_range]
      exact ⟨fun ⟨_, ⟨a, ha⟩, hx⟩ ↦ ⟨a, (congrArg Subtype.val ha).trans hx⟩,
        fun ⟨a, hx⟩ ↦ ⟨πK a ξK, ⟨a, rfl⟩, hx⟩⟩
    have hmem : (η : H) ∈ closure (Subtype.val '' Set.range fun a : A ↦ πK a ξK) := by
      rw [himg]
      exact η.2
    exact (Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image
      (s := Set.range fun a : A ↦ πK a ξK)).symm ▸ hmem
  let U : ω.GNS ≃ₗᵢ[ℂ] K := ω.gnsEquiv πK.toNonUnitalStarAlgHom ξK hcycK hω
  let UCLM : ω.GNS →L[ℂ] K := U.toContinuousLinearEquiv.toContinuousLinearMap
  let UinvCLM : K →L[ℂ] ω.GNS := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hUCLM_adj : UCLM.adjoint = UinvCLM := by
    rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    exact U.symm.inner_map_eq_flip x y
  have hUinv_comp : UinvCLM.comp UCLM = 1 := by
    ext x; simp [UCLM, UinvCLM]
  have hU_comp_inv : UCLM.comp UinvCLM = 1 := by
    ext y; simp [UCLM, UinvCLM]
  have hadj_sub : K.subtypeL.adjoint = K.orthogonalProjectionOnto := by
    rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro v u
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right u v
  have horth_sub : K.orthogonalProjectionOnto.comp K.subtypeL = 1 := by
    ext v; simp
  have hsub_orth : K.subtypeL.comp K.orthogonalProjectionOnto = K.starProjection := by
    ext v; simp
  let V : ω.GNS →L[ℂ] H := K.subtypeL.comp UCLM
  have hV_adj : V.adjoint = UinvCLM.comp K.orthogonalProjectionOnto := by
    rw [ContinuousLinearMap.adjoint_comp, hUCLM_adj, hadj_sub]
  have hV_iso : V.adjoint.comp V = 1 := by
    rw [hV_adj, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc K.orthogonalProjectionOnto, horth_sub,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, hUinv_comp]
  have hV_vec : V ω.gnsVector = ξ := by
    change ((U ω.gnsVector : K) : H) = ξ
    rw [ω.gnsEquiv_apply_gnsVector πK ξK hcycK hω]
  have hV_int : ∀ a : A, V.comp (ω.gnsStarAlgHom a) = (π a).comp V := by
    intro a; ext x
    change ((U (ω.gnsStarAlgHom a x) : K) : H) = π a ((U x : K) : H)
    rw [ω.gnsEquiv_intertwines_unital πK ξK hcycK hω a x]
    rfl
  have hV_comp : ∀ a : A, V.adjoint.comp ((π a).comp V) = ω.gnsStarAlgHom a := by
    intro a
    rw [← hV_int a, ← ContinuousLinearMap.comp_assoc, hV_iso, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp]
  have hV_proj_eq : V.comp V.adjoint = K.starProjection := by
    rw [hV_adj, ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc UCLM,
      hU_comp_inv, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, hsub_orth]
  have hP_adj : K.starProjection.adjoint = K.starProjection :=
    eq_comm.mp ((ContinuousLinearMap.eq_adjoint_iff K.starProjection K.starProjection).mpr
      fun u v ↦ K.inner_starProjection_left_eq_right u v)
  have hP_comp_pi : ∀ a : A,
      K.starProjection.comp ((π a).comp K.starProjection) = (π a).comp K.starProjection := by
    intro a; ext x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact K.starProjection_eq_self_iff.mpr (hK_inv a _ (K.starProjection_apply_mem x))
  have hV_proj : ∀ a : A, (V.comp V.adjoint).comp (π a) = (π a).comp (V.comp V.adjoint) := by
    intro a
    rw [hV_proj_eq]
    have hadj := congrArg ContinuousLinearMap.adjoint (hP_comp_pi (star a))
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hP_adj,
      ← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_star,
      ContinuousLinearMap.comp_assoc] at hadj
    exact hadj.symm.trans (hP_comp_pi a)
  exact ⟨V, hV_iso, hV_vec, hV_int, hV_comp, hV_proj⟩

/-- Any representation `(π, H, ξ)` of a state `φ` admits a linear isometry
`V : gnsSpace φ hφ →L[ℂ] H` intertwining `(gnsRep φ hφ, gnsVec φ hφ)` with `(π, ξ)` whose range
projection commutes with `π`. -/
theorem IsStateRep.exists_isometry_intertwining
    {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {φ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A)
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {ξ : H} (hrep : IsStateRep φ π ξ) :
    ∃ V : gnsSpace φ hφ →L[ℂ] H,
      V.adjoint.comp V = 1 ∧
      V (gnsVec φ hφ) = ξ ∧
      (∀ a : A, V.comp (gnsRep φ hφ a) = (π a).comp V) ∧
      (∀ a : A, V.adjoint.comp ((π a).comp V) = gnsRep φ hφ a) ∧
      (∀ a : A, (V.comp V.adjoint).comp (π a) = (π a).comp (V.comp V.adjoint)) :=
  exists_gns_isometry_intertwining (TauCeti.stateToPositiveLinearMap φ hφ) π ξ hrep.2

end GNSIsometry

/-! ### Dilation Order, Representation Independence, Partial Order, and UEP Characterization -/

section CPHelpers

private lemma clm_mul_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T₁ T₂ : E →L[ℂ] E) (x : E) : (T₁ * T₂) x = T₁ (T₂ x) := rfl

private noncomputable def cpAdd {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [PartialOrder A] [PartialOrder B] [StarOrderedRing A] [StarOrderedRing B]
    (Φ₁ Φ₂ : A →CP B) : A →CP B where
  toLinearMap := Φ₁.toLinearMap + Φ₂.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have h : M.map (Φ₁.toLinearMap + Φ₂.toLinearMap) = M.map Φ₁ + M.map Φ₂ := by
      ext i j; rfl
    rw [h]
    exact add_nonneg (Φ₁.map_cstarMatrix_nonneg' k M hM) (Φ₂.map_cstarMatrix_nonneg' k M hM)

@[simp]
private lemma cpAdd_apply {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [PartialOrder A] [PartialOrder B] [StarOrderedRing A] [StarOrderedRing B]
    (Φ₁ Φ₂ : A →CP B) (a : A) : cpAdd Φ₁ Φ₂ a = Φ₁ a + Φ₂ a := rfl

private noncomputable def compressCP {A H K : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Φ : A →CP (K →L[ℂ] K)) (V : H →L[ℂ] K) : A →CP (H →L[ℂ] H) :=
  CStarAlgebra.compressionCP Φ.stinespringRep.toNonUnitalStarAlgHom (Φ.stinespringOp.comp V)

@[simp]
private lemma compressCP_apply {A H K : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Φ : A →CP (K →L[ℂ] K)) (V : H →L[ℂ] K) (a : A) :
    compressCP Φ V a = V.adjoint.comp ((Φ a).comp V) := by
  rw [compressCP, CStarAlgebra.compressionCP_apply, ContinuousLinearMap.adjoint_comp]
  change V.adjoint.comp ((Φ.stinespringOp.adjoint.comp ((Φ.stinespringRep a).comp
    Φ.stinespringOp)).comp V) = V.adjoint.comp ((Φ a).comp V)
  rw [Φ.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp a]

private lemma stinespring_apply_eq {A H : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Φ : A →CP (H →L[ℂ] H)) (a : A) (x : H) :
    Φ.stinespringOp.adjoint (Φ.stinespringRep a (Φ.stinespringOp x)) = Φ a x :=
  DFunLike.congr_fun (Φ.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp a) x

private lemma inner_stinespringOp_stinespringRep {A H : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Φ : A →CP (H →L[ℂ] H)) (a : A) (x y : H) :
    ⟪Φ.stinespringOp x, Φ.stinespringRep a (Φ.stinespringOp y)⟫_ℂ = ⟪x, Φ a y⟫_ℂ := by
  rw [← stinespring_apply_eq Φ a y, ContinuousLinearMap.adjoint_inner_right]

private lemma norm_apply_eq_of_adjoint_comp_self {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {V : H →L[ℂ] K} (hV : V.adjoint.comp V = 1) (x : H) : ‖V x‖ = ‖x‖ := by
  have hsq : ⟪V x, V x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply, hV,
      one_apply_eq_self]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hsq
  have hsq_real : ‖V x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_real

end CPHelpers

section LiftedHilbert

private structure LiftedHilbert.{u, w} (H : Type u) : Type (max u w) where
  down : H

private instance instAddCommGroupLiftedHilbert.{u, w} (H : Type u) [AddCommGroup H] :
    AddCommGroup (LiftedHilbert.{u, w} H) where
  add x y := ⟨x.down + y.down⟩
  add_assoc x y z := congrArg LiftedHilbert.mk (add_assoc x.down y.down z.down)
  zero := ⟨0⟩
  zero_add x := congrArg LiftedHilbert.mk (zero_add x.down)
  add_zero x := congrArg LiftedHilbert.mk (add_zero x.down)
  nsmul n x := ⟨n • x.down⟩
  nsmul_zero x := congrArg LiftedHilbert.mk (zero_nsmul x.down)
  nsmul_succ n x := congrArg LiftedHilbert.mk (succ_nsmul x.down n)
  neg x := ⟨-x.down⟩
  sub x y := ⟨x.down - y.down⟩
  sub_eq_add_neg x y := congrArg LiftedHilbert.mk (sub_eq_add_neg x.down y.down)
  zsmul n x := ⟨n • x.down⟩
  zsmul_zero' x := congrArg LiftedHilbert.mk (zero_zsmul x.down)
  zsmul_succ' n x := congrArg LiftedHilbert.mk (by
    change ((n + 1 : ℕ) : ℤ) • x.down = (n : ℤ) • x.down + x.down
    rw [natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' n x := congrArg LiftedHilbert.mk (by
    change Int.negSucc n • x.down = -(((n + 1 : ℕ) : ℤ) • x.down)
    rw [Int.negSucc_eq, neg_smul, ← Int.natCast_succ])
  neg_add_cancel x := congrArg LiftedHilbert.mk (neg_add_cancel x.down)
  add_comm x y := congrArg LiftedHilbert.mk (add_comm x.down y.down)

private noncomputable instance instModuleLiftedHilbert.{u, w} (H : Type u)
    [AddCommGroup H] [Module ℂ H] :
    Module ℂ (LiftedHilbert.{u, w} H) where
  smul c x := ⟨c • x.down⟩
  one_smul x := congrArg LiftedHilbert.mk (one_smul ℂ x.down)
  mul_smul c d x := congrArg LiftedHilbert.mk (mul_smul c d x.down)
  smul_zero c := congrArg LiftedHilbert.mk (smul_zero c)
  smul_add c x y := congrArg LiftedHilbert.mk (smul_add c x.down y.down)
  add_smul c d x := congrArg LiftedHilbert.mk (add_smul c d x.down)
  zero_smul x := congrArg LiftedHilbert.mk (zero_smul ℂ x.down)

private noncomputable abbrev liftedCore.{u, w} (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :
    InnerProductSpace.Core ℂ (LiftedHilbert.{u, w} H) where
  inner x y := ⟪x.down, y.down⟫_ℂ
  conj_inner_symm _ _ := inner_conj_symm _ _
  re_inner_nonneg _ := inner_self_nonneg
  add_left _ _ _ := inner_add_left _ _ _
  smul_left _ _ _ := inner_smul_left _ _ _
  definite x hx := by cases x; congr; exact inner_self_eq_zero.mp hx

private noncomputable instance instNormedAddCommGroupLiftedHilbert.{u, w} (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    NormedAddCommGroup (LiftedHilbert.{u, w} H) :=
  (liftedCore H).toNormedAddCommGroup

private noncomputable instance instInnerProductSpaceLiftedHilbert.{u, w} (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    InnerProductSpace ℂ (LiftedHilbert.{u, w} H) :=
  InnerProductSpace.ofCore (liftedCore H).toCore

end LiftedHilbert

section DilationOrderDefs

/-- The **dilation relation** `φ ≤_D ψ` on `TauCeti.stateSpace A` relative to an operator
subsystem `S : OperatorSubsystem A`: there exists a UCP map
`Φ : A →CP (gnsSpace φ.1 φ.2 →L[ℂ] gnsSpace φ.1 φ.2)` extending `gnsRep φ.1 φ.2` on `S` and
recovering `ψ` as the vector state at `gnsVec φ.1 φ.2`. -/
def DilationLe {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (S : OperatorSubsystem A) (φ ψ : TauCeti.stateSpace A) : Prop :=
  ∃ Φ : A →CP (gnsSpace φ.1 φ.2 →L[ℂ] gnsSpace φ.1 φ.2),
    Φ 1 = 1 ∧ (∀ s ∈ S, Φ s = gnsRep φ.1 φ.2 s) ∧
      ∀ a : A, ⟪gnsVec φ.1 φ.2, Φ a (gnsVec φ.1 φ.2)⟫_ℂ = ψ.1 a

/-- Definitional unfolding of `DilationLe`. -/
theorem dilationLe_def {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (S : OperatorSubsystem A) (φ ψ : TauCeti.stateSpace A) :
    DilationLe S φ ψ =
      (∃ Φ : A →CP (gnsSpace φ.1 φ.2 →L[ℂ] gnsSpace φ.1 φ.2),
        Φ 1 = 1 ∧ (∀ s ∈ S, Φ s = gnsRep φ.1 φ.2 s) ∧
          ∀ a : A, ⟪gnsVec φ.1 φ.2, Φ a (gnsVec φ.1 φ.2)⟫_ℂ = ψ.1 a) := rfl

/-- Maximality of an element `x : α` with respect to a binary relation `R : α → α → Prop`. -/
def IsMaximal {α : Type*} (R : α → α → Prop) (x : α) : Prop :=
  ∀ y : α, R x y → y = x

/-- Definitional unfolding of `IsMaximal`. -/
theorem isMaximal_def {α : Type*} (R : α → α → Prop) (x : α) :
    IsMaximal R x = (∀ y : α, R x y → y = x) := rfl

/-- Equivalence characterization of `IsMaximal`. -/
@[simp, grind =]
theorem isMaximal_iff {α : Type*} {R : α → α → Prop} {x : α} :
    IsMaximal R x ↔ ∀ y : α, R x y → y = x := Iff.rfl

end DilationOrderDefs

section Proposition21

private lemma dilationLe_imp_isStateRep_aux
    {A H₀ H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : OperatorSubsystem A) (π₀ : A →⋆ₐ[ℂ] (H₀ →L[ℂ] H₀)) (ξ₀ : H₀) (ψ₁ : WeakDual ℂ A)
    (h : ∃ Φ₀ : A →CP (H₀ →L[ℂ] H₀),
      Φ₀ 1 = 1 ∧ (∀ s ∈ S, Φ₀ s = π₀ s) ∧ ∀ a : A, ⟪ξ₀, Φ₀ a ξ₀⟫_ℂ = ψ₁ a)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (hV : ∃ V : H₀ →L[ℂ] H,
      V.adjoint.comp V = 1 ∧ V ξ₀ = ξ ∧
      (∀ a : A, V.comp (π₀ a) = (π a).comp V) ∧
      (∀ a : A, (V.comp V.adjoint).comp (π a) = (π a).comp (V.comp V.adjoint))) :
    ∃ Φ : A →CP (H →L[ℂ] H),
      Φ 1 = 1 ∧ (∀ s ∈ S, Φ s = π s) ∧ ∀ a : A, ⟪ξ, Φ a ξ⟫_ℂ = ψ₁ a := by
  obtain ⟨Φ₀, hΦ₀1, hΦ₀S, hΦ₀vec⟩ := h
  obtain ⟨V, hV_iso, hV_vec, hV_int, hV_proj⟩ := hV
  let P : H →L[ℂ] H := V.comp V.adjoint
  have hP_adj : P.adjoint = P := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hQ_adj : (1 - P).adjoint = 1 - P := by
    rw [map_sub, ContinuousLinearMap.adjoint_one, hP_adj]
  have hP_idem : P.comp P = P := by
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc V.adjoint, hV_iso,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  let Φ₁ := compressCP Φ₀ V.adjoint
  let Φ₂ := CStarAlgebra.compressionCP π.toNonUnitalStarAlgHom (1 - P)
  let Φ := cpAdd Φ₁ Φ₂
  have hΦ_eq : ∀ (a : A) (x : H),
      Φ a x = V (Φ₀ a (V.adjoint x)) + (1 - P) (π a ((1 - P) x)) := fun a x ↦ by
    rw [cpAdd_apply, add_apply, compressCP_apply, CStarAlgebra.compressionCP_apply, hQ_adj]
    simp [ContinuousLinearMap.adjoint_adjoint]
    abel
  refine ⟨Φ, ?_, ?_, ?_⟩
  · ext x
    rw [hΦ_eq 1 x, hΦ₀1, one_apply_eq_self, map_one, one_apply_eq_self, one_apply_eq_self]
    have hPx : P (P x) = P x := DFunLike.congr_fun hP_idem x
    change V (V.adjoint x) + (x - P x - P (x - P x)) = x
    rw [map_sub, hPx]
    change P x + (x - P x - (P x - P x)) = x
    abel
  · intro s hs
    ext x
    rw [hΦ_eq s x, hΦ₀S s hs]
    have h1 : V (π₀ s (V.adjoint x)) = π s (P x) := by
      have hint := DFunLike.congr_fun (hV_int s) (V.adjoint x)
      simpa [P] using hint
    have h2 : (1 - P) (π s ((1 - P) x)) = π s x - π s (P x) := by
      have hcomm : P (π s x) = π s (P x) := DFunLike.congr_fun (hV_proj s) x
      have hPx : P (P (π s x)) = P (π s x) := DFunLike.congr_fun hP_idem (π s x)
      rw [sub_apply, one_apply_eq_self, sub_apply, one_apply_eq_self, map_sub, map_sub,
        ← hcomm, hPx, hcomm]
      abel
    rw [h1, h2, add_sub_cancel]
  · intro a
    have hVξ : V.adjoint ξ = ξ₀ := by
      rw [← hV_vec, ← ContinuousLinearMap.comp_apply, hV_iso, one_apply_eq_self]
    have hQξ : (1 - P) ξ = 0 := by
      rw [sub_apply, one_apply_eq_self]
      change ξ - V (V.adjoint ξ) = 0
      rw [hVξ, hV_vec, sub_self]
    rw [hΦ_eq a ξ, hQξ, map_zero, map_zero, add_zero,
      ← ContinuousLinearMap.adjoint_inner_left, hVξ, hΦ₀vec a]

private lemma dilationLe_imp_isStateRep
    {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : OperatorSubsystem A} {φ ψ : TauCeti.stateSpace A}
    (h : DilationLe S φ ψ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (hrep : IsStateRep φ.1 π ξ) :
    ∃ Φ : A →CP (H →L[ℂ] H),
      Φ 1 = 1 ∧ (∀ s ∈ S, Φ s = π s) ∧ ∀ a : A, ⟪ξ, Φ a ξ⟫_ℂ = ψ.1 a := by
  obtain ⟨V, hV_iso, hV_vec, hV_int, _, hV_proj⟩ := hrep.exists_isometry_intertwining φ.2
  exact dilationLe_imp_isStateRep_aux S (gnsRep φ.1 φ.2) (gnsVec φ.1 φ.2) ψ.1 h π ξ
    ⟨V, hV_iso, hV_vec, hV_int, hV_proj⟩

private lemma dilationLe_iff_forall_isStateRep_aux.{u, w}
    {A : Type u} {H₀ : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    (S : OperatorSubsystem A) (π₀ : A →⋆ₐ[ℂ] (H₀ →L[ℂ] H₀)) (ξ₀ : H₀) (φ₁ ψ₁ : WeakDual ℂ A)
    (hrep₀ : IsStateRep φ₁ π₀ ξ₀)
    (h : ∀ {H : Type (max u w)} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H),
        IsStateRep φ₁ π ξ →
        ∃ Φ : A →CP (H →L[ℂ] H),
          Φ 1 = 1 ∧ (∀ s ∈ S, Φ s = π s) ∧ ∀ a : A, ⟪ξ, Φ a ξ⟫_ℂ = ψ₁ a) :
    ∃ Φ₀ : A →CP (H₀ →L[ℂ] H₀),
      Φ₀ 1 = 1 ∧ (∀ s ∈ S, Φ₀ s = π₀ s) ∧ ∀ a : A, ⟪ξ₀, Φ₀ a ξ₀⟫_ℂ = ψ₁ a := by
  let K := LiftedHilbert.{u, w} H₀
  let U : H₀ ≃ₗᵢ[ℂ] K :=
    { toFun := LiftedHilbert.mk
      invFun := LiftedHilbert.down
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
          norm_sq_eq_re_inner (𝕜 := ℂ)]
        rfl }
  have _ : CompleteSpace K :=
    (completeSpace_iff_isComplete_range U.symm.isometry.isUniformInducing).mpr
      (by rw [U.symm.surjective.range_eq]; exact isComplete_univ)
  let UCLM : H₀ →L[ℂ] K := U.toContinuousLinearEquiv.toContinuousLinearMap
  let UinvCLM : K →L[ℂ] H₀ := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hUCLM_adj : UCLM.adjoint = UinvCLM := by
    rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    exact U.symm.inner_map_eq_flip x y
  have hUinv_adj : UinvCLM.adjoint = UCLM := by
    rw [← hUCLM_adj, ContinuousLinearMap.adjoint_adjoint]
  have hU_comp_inv : UCLM.comp UinvCLM = 1 := by
    ext y; simp [UCLM, UinvCLM]
  let πK : A →⋆ₐ[ℂ] (K →L[ℂ] K) :=
    { toFun := fun a ↦ UCLM.comp ((π₀ a).comp UinvCLM)
      map_one' := by
        rw [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
        exact hU_comp_inv
      map_mul' := fun a b ↦ by
        rw [map_mul]
        ext y; simp [UCLM, UinvCLM, mul_apply_eq_comp]
      map_zero' := by
        rw [map_zero, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
      map_add' := fun a b ↦ by
        rw [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.comp_smul, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
          hU_comp_inv, ← Algebra.algebraMap_eq_smul_one]
      map_star' := fun a ↦ by
        have hstar : (π₀ a).adjoint = π₀ (star a) := by
          rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.adjoint_comp, hUCLM_adj, hUinv_adj, hstar,
          ContinuousLinearMap.comp_assoc] }
  let ξK : K := U ξ₀
  have hrepK : IsStateRep φ₁ πK ξK := by
    refine ⟨?_, fun a ↦ ?_⟩
    · simp [ξK, U.norm_map, hrep₀.1]
    · change ⟪U ξ₀, U (π₀ a ξ₀)⟫_ℂ = φ₁ a
      rw [U.inner_map_map, hrep₀.2 a]
  obtain ⟨ΦK, hΦK1, hΦKS, hΦKvec⟩ := h πK ξK hrepK
  refine ⟨compressCP ΦK UCLM, ?_, ?_, ?_⟩
  · rw [compressCP_apply, hΦK1, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
      hUCLM_adj]
    ext x; simp [UCLM, UinvCLM]
  · intro s hs
    rw [compressCP_apply, hΦKS s hs]
    ext x; simp [πK, UCLM, UinvCLM]
  · intro a
    rw [compressCP_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
    exact hΦKvec a

/-- **Representation independence of the dilation order (universal form)**: `φ ≤_D ψ` holds if
and only if for every representation `(π, H, ξ)` of `φ` (in `Type (max u w)`), there exists a UCP
map `Φ : A →CP (H →L[ℂ] H)` agreeing with `π` on `S` such that `⟪ξ, Φ a ξ⟫_ℂ = ψ a` for all
`a : A`. -/
theorem dilationLe_iff_forall_isStateRep.{u, w}
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (S : OperatorSubsystem A) (φ ψ : TauCeti.stateSpace A) :
    DilationLe S φ ψ ↔
      ∀ {H : Type (max u w)} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H),
        IsStateRep φ.1 π ξ →
        ∃ Φ : A →CP (H →L[ℂ] H),
          Φ 1 = 1 ∧ (∀ s ∈ S, Φ s = π s) ∧ ∀ a : A, ⟪ξ, Φ a ξ⟫_ℂ = ψ.1 a :=
  ⟨fun h {_H} _ _ _ π ξ hrep ↦ dilationLe_imp_isStateRep h π ξ hrep, fun h ↦
    dilationLe_iff_forall_isStateRep_aux.{u, w} S (gnsRep φ.1 φ.2) (gnsVec φ.1 φ.2) φ.1 ψ.1
      (isStateRep_gns φ.1 φ.2) h⟩

/-- **Representation independence of the dilation order (existential form)**: `φ ≤_D ψ` holds if
and only if there exists a representation `(π, H, ξ)` of `φ` and a UCP map
`Φ : A →CP (H →L[ℂ] H)` agreeing with `π` on `S` such that `⟪ξ, Φ a ξ⟫_ℂ = ψ a` for all
`a : A`. -/
theorem dilationLe_iff_exists_isStateRep.{u}
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (S : OperatorSubsystem A) (φ ψ : TauCeti.stateSpace A) :
    DilationLe S φ ψ ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H),
        IsStateRep φ.1 π ξ ∧
        ∃ Φ : A →CP (H →L[ℂ] H),
          Φ 1 = 1 ∧ (∀ s ∈ S, Φ s = π s) ∧ ∀ a : A, ⟪ξ, Φ a ξ⟫_ℂ = ψ.1 a := by
  refine ⟨fun ⟨Φ, hΦ1, hΦS, hΦvec⟩ ↦
    ⟨gnsSpace φ.1 φ.2, inferInstance, inferInstance, inferInstance,
      gnsRep φ.1 φ.2, gnsVec φ.1 φ.2, isStateRep_gns φ.1 φ.2, Φ, hΦ1, hΦS, hΦvec⟩, ?_⟩
  rintro ⟨H, _, _, _, π, ξ, hrep, Φ, hΦ1, hΦS, hΦvec⟩
  obtain ⟨V, hV_iso, hV_vec, _, hV_comp, _⟩ := hrep.exists_isometry_intertwining φ.2
  refine ⟨compressCP Φ V, ?_, ?_, ?_⟩
  · rw [compressCP_apply, hΦ1, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, hV_iso]
  · intro s hs
    rw [compressCP_apply, hΦS s hs, hV_comp s]
  · intro a
    rw [compressCP_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, hV_vec, hΦvec a]

end Proposition21

section PartialOrderProperties

private lemma forall_mem_of_one_mem_of_left_mul {A : Type*} [CStarAlgebra A]
    {S : OperatorSubsystem A} (hS : S.cstarClosure = ⊤)
    (ℬ : Submodule ℂ A) (hclosed : IsClosed (ℬ : Set A))
    (h1 : (1 : A) ∈ ℬ) (hmul : ∀ s ∈ S, ∀ a ∈ ℬ, s * a ∈ ℬ) (a : A) :
    a ∈ ℬ := by
  let 𝒯 : StarSubalgebra ℂ A :=
    { carrier := {x : A | (∀ b ∈ ℬ, x * b ∈ ℬ) ∧ (∀ b ∈ ℬ, star x * b ∈ ℬ)}
      mul_mem' := fun {x y} hx hy ↦
        ⟨fun b hb ↦ by rw [mul_assoc]; exact hx.1 _ (hy.1 b hb),
         fun b hb ↦ by rw [star_mul, mul_assoc]; exact hy.2 _ (hx.2 b hb)⟩
      one_mem' := ⟨fun b hb ↦ by simp [hb], fun b hb ↦ by simp [hb]⟩
      add_mem' := fun {x y} hx hy ↦
        ⟨fun b hb ↦ by rw [add_mul]; exact ℬ.add_mem (hx.1 b hb) (hy.1 b hb),
         fun b hb ↦ by rw [star_add, add_mul]; exact ℬ.add_mem (hx.2 b hb) (hy.2 b hb)⟩
      zero_mem' := ⟨fun b _ ↦ by simp [ℬ.zero_mem], fun b _ ↦ by simp [ℬ.zero_mem]⟩
      algebraMap_mem' := fun c ↦
        ⟨fun b hb ↦ by
           rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; exact ℬ.smul_mem c hb,
         fun b hb ↦ by
           rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, smul_mul_assoc, one_mul]
           exact ℬ.smul_mem _ hb⟩
      star_mem' := fun {x} hx ↦ ⟨hx.2, fun b hb ↦ by simpa using hx.1 b hb⟩ }
  have hS_sub : (S : Set A) ⊆ 𝒯 := fun s hs ↦ ⟨hmul s hs, hmul (star s) (star_mem hs)⟩
  have hadj_le : StarAlgebra.adjoin ℂ (S : Set A) ≤ 𝒯 := StarAlgebra.adjoin_le hS_sub
  have h_sub_B : (S.cstarClosure : Set A) ⊆ ℬ := by
    rw [OperatorSubsystem.cstarClosure_def]
    refine Submodule.topologicalClosure_minimal
      (s := (StarAlgebra.adjoin ℂ (S : Set A)).toSubmodule) (t := ℬ) ?_ hclosed
    intro x hx
    simpa using (hadj_le hx).1 1 h1
  have ha_mem : a ∈ S.cstarClosure := by rw [hS]; trivial
  exact h_sub_B ha_mem

private lemma norm_sub_sq_complex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) :
    ((‖u - v‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ - ⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ + ⟪v, v⟫_ℂ := by
  have hnorm_sq : ∀ w : E, ((‖w‖ ^ 2 : ℝ) : ℂ) = ⟪w, w⟫_ℂ := fun w ↦ by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [hnorm_sq (u - v), inner_sub_left, inner_sub_right, inner_sub_right]
  ring

/-- **Reflexivity of the dilation order**: `φ ≤_D φ` for every state `φ ∈ TauCeti.stateSpace A`. -/
theorem dilationLe_refl {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (S : OperatorSubsystem A) (φ : TauCeti.stateSpace A) :
    DilationLe S φ φ := by
  refine ⟨CStarAlgebra.compressionCP (gnsRep φ.1 φ.2).toNonUnitalStarAlgHom 1, ?_, ?_, ?_⟩
  · rw [CStarAlgebra.compressionCP_apply, ContinuousLinearMap.adjoint_one,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
    exact map_one (gnsRep φ.1 φ.2)
  · intro s _
    rw [CStarAlgebra.compressionCP_apply, ContinuousLinearMap.adjoint_one,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
    rfl
  · intro a
    rw [CStarAlgebra.compressionCP_apply, ContinuousLinearMap.adjoint_one,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
    exact inner_gnsVec_gnsRep φ.1 φ.2 a

/-- **Transitivity of the dilation order**: if `φ ≤_D ψ` and `ψ ≤_D χ`, then `φ ≤_D χ`. -/
theorem dilationLe_trans.{u} {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (S : OperatorSubsystem A) {φ ψ χ : TauCeti.stateSpace A}
    (hφψ : DilationLe S φ ψ) (hψχ : DilationLe S ψ χ) :
    DilationLe S φ χ := by
  obtain ⟨Φ₁, hΦ₁1, hΦ₁S, hΦ₁vec⟩ := hφψ
  let K := Φ₁.StinespringSpace
  let ρ := Φ₁.stinespringRep
  let V := Φ₁.stinespringOp
  have hV_iso : V.adjoint.comp V = 1 := by
    rw [Φ₁.stinespringOp_adjoint_comp_self, hΦ₁1]
  let η : K := V (gnsVec φ.1 φ.2)
  have hrep_ψ : IsStateRep ψ.1 ρ η := by
    refine ⟨?_, fun a ↦ ?_⟩
    · rw [norm_apply_eq_of_adjoint_comp_self hV_iso, norm_gnsVec]
    · rw [← ContinuousLinearMap.adjoint_inner_right,
        stinespring_apply_eq Φ₁ a (gnsVec φ.1 φ.2), hΦ₁vec a]
  obtain ⟨Φ₂, hΦ₂1, hΦ₂S, hΦ₂vec⟩ :=
    (dilationLe_iff_forall_isStateRep.{u, u} S ψ χ).mp hψχ ρ η hrep_ψ
  refine ⟨compressCP Φ₂ V, ?_, ?_, ?_⟩
  · rw [compressCP_apply, hΦ₂1, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, hV_iso]
  · intro s hs
    rw [compressCP_apply, hΦ₂S s hs,
      Φ₁.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp s, hΦ₁S s hs]
  · intro a
    rw [compressCP_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
    exact hΦ₂vec a

private lemma dilationLe_antisymm_aux.{u}
    {A : Type u} {H₀ : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    {S : OperatorSubsystem A} (hS : S.cstarClosure = ⊤)
    (π₀ : A →⋆ₐ[ℂ] (H₀ →L[ℂ] H₀)) (ξ₀ : H₀) (hξ₀ : ‖ξ₀‖ = 1) (φ₁ ψ₁ : WeakDual ℂ A)
    (hφ_vec : ∀ a : A, ⟪ξ₀, π₀ a ξ₀⟫_ℂ = φ₁ a)
    (hD₁ : ∃ Φ₁ : A →CP (H₀ →L[ℂ] H₀),
      Φ₁ 1 = 1 ∧ (∀ s ∈ S, Φ₁ s = π₀ s) ∧ ∀ a : A, ⟪ξ₀, Φ₁ a ξ₀⟫_ℂ = ψ₁ a)
    (hD₂ : ∀ {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (η : K),
        IsStateRep ψ₁ ρ η →
        ∃ Φ₂ : A →CP (K →L[ℂ] K),
          Φ₂ 1 = 1 ∧ (∀ s ∈ S, Φ₂ s = ρ s) ∧ ∀ a : A, ⟪η, Φ₂ a η⟫_ℂ = φ₁ a) :
    φ₁ = ψ₁ := by
  obtain ⟨Φ₁, hΦ₁1, hΦ₁S, hΦ₁vec⟩ := hD₁
  let K₁ := Φ₁.StinespringSpace
  let ρ₁ := Φ₁.stinespringRep
  let V₁ := Φ₁.stinespringOp
  have hV₁_iso : V₁.adjoint.comp V₁ = 1 := by
    rw [Φ₁.stinespringOp_adjoint_comp_self, hΦ₁1]
  have hrep_ψ : IsStateRep ψ₁ ρ₁ (V₁ ξ₀) := by
    refine ⟨?_, fun a ↦ ?_⟩
    · rw [norm_apply_eq_of_adjoint_comp_self hV₁_iso, hξ₀]
    · rw [← ContinuousLinearMap.adjoint_inner_right, stinespring_apply_eq Φ₁ a ξ₀, hΦ₁vec a]
  obtain ⟨Φ₂, hΦ₂1, hΦ₂S, hΦ₂vec⟩ := hD₂ ρ₁ (V₁ ξ₀) hrep_ψ
  let K₂ := Φ₂.StinespringSpace
  let ρ₂ := Φ₂.stinespringRep
  let V₂ := Φ₂.stinespringOp
  have hV₂_iso : V₂.adjoint.comp V₂ = 1 := by
    rw [Φ₂.stinespringOp_adjoint_comp_self, hΦ₂1]
  let Ψ : A →CP (H₀ →L[ℂ] H₀) := compressCP Φ₂ V₁
  let ℬ : Submodule ℂ A :=
    { carrier := {a : A | ρ₁ a (V₁ ξ₀) = V₁ (π₀ a ξ₀) ∧ ρ₂ a (V₂ (V₁ ξ₀)) = V₂ (V₁ (π₀ a ξ₀))}
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, map_add, add_apply] at ha hb ⊢
        exact ⟨by rw [ha.1, hb.1], by rw [ha.2, hb.2]⟩
      zero_mem' := by simp
      smul_mem' := fun c {a} ha ↦ by
        simp only [Set.mem_ofPred_eq, map_smul, smul_apply] at ha ⊢
        exact ⟨by rw [ha.1], by rw [ha.2]⟩ }
  have hℬ_closed : IsClosed (ℬ : Set A) := by
    have h1_cont : Continuous (fun a : A ↦ ρ₁ a (V₁ ξ₀)) :=
      (ContinuousLinearMap.apply ℂ K₁ (V₁ ξ₀)).continuous.comp
        ρ₁.toNonUnitalStarAlgHom.toContinuousLinearMap.continuous
    have h2_cont : Continuous (fun a : A ↦ V₁ (π₀ a ξ₀)) :=
      V₁.continuous.comp ((ContinuousLinearMap.apply ℂ H₀ ξ₀).continuous.comp
        π₀.toNonUnitalStarAlgHom.toContinuousLinearMap.continuous)
    have h3_cont : Continuous (fun a : A ↦ ρ₂ a (V₂ (V₁ ξ₀))) :=
      (ContinuousLinearMap.apply ℂ K₂ (V₂ (V₁ ξ₀))).continuous.comp
        ρ₂.toNonUnitalStarAlgHom.toContinuousLinearMap.continuous
    have h4_cont : Continuous (fun a : A ↦ V₂ (V₁ (π₀ a ξ₀))) :=
      V₂.continuous.comp h2_cont
    exact (isClosed_eq h1_cont h2_cont).inter (isClosed_eq h3_cont h4_cont)
  have hℬ_one : (1 : A) ∈ ℬ := by simp [ℬ]
  have hℬ_mul : ∀ s ∈ S, ∀ a ∈ ℬ, s * a ∈ ℬ := by
    intro s hs a ha
    let x := π₀ a ξ₀
    have hx₁ : V₁ x = ρ₁ a (V₁ ξ₀) := ha.1.symm
    have hx₂ : V₂ (V₁ x) = ρ₂ a (V₂ (V₁ ξ₀)) := ha.2.symm
    have hstep1 : ((‖ρ₁ s (V₁ x) - V₁ (π₀ s x)‖ ^ 2 : ℝ) : ℂ) =
        ⟪x, Φ₁ (star s * s) x⟫_ℂ - ⟪π₀ s x, π₀ s x⟫_ℂ := by
      rw [norm_sub_sq_complex]
      have huu : ⟪ρ₁ s (V₁ x), ρ₁ s (V₁ x)⟫_ℂ = ⟪x, Φ₁ (star s * s) x⟫_ℂ := by
        dsimp only [V₁, ρ₁]
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          ← map_star, ← clm_mul_apply, ← map_mul, inner_stinespringOp_stinespringRep]
      have hvu : ⟪V₁ (π₀ s x), ρ₁ s (V₁ x)⟫_ℂ = ⟪π₀ s x, π₀ s x⟫_ℂ := by
        dsimp only [V₁, ρ₁]
        rw [inner_stinespringOp_stinespringRep, hΦ₁S s hs]
      have huv : ⟪ρ₁ s (V₁ x), V₁ (π₀ s x)⟫_ℂ = ⟪π₀ s x, π₀ s x⟫_ℂ := by
        rw [← inner_conj_symm, hvu, inner_conj_symm]
      have hvv : ⟪V₁ (π₀ s x), V₁ (π₀ s x)⟫_ℂ = ⟪π₀ s x, π₀ s x⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply, hV₁_iso,
          one_apply_eq_self]
      rw [huu, hvu, huv, hvv]
      ring
    have hphi_ss : ⟪x, Φ₁ (star s * s) x⟫_ℂ = ⟪ρ₁ s (V₁ x), ρ₁ s (V₁ x)⟫_ℂ := by
      dsimp only [V₁, ρ₁]
      rw [← inner_stinespringOp_stinespringRep Φ₁ (star s * s) x x,
        map_mul, clm_mul_apply, map_star, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    have huu2 : ⟪ρ₂ s (V₂ (V₁ x)), ρ₂ s (V₂ (V₁ x))⟫_ℂ = ⟪x, Ψ (star s * s) x⟫_ℂ := by
      dsimp only [V₂, ρ₂, Ψ]
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, ← clm_mul_apply, ← map_mul, inner_stinespringOp_stinespringRep,
        compressCP_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right]
    have hstep2 : ((‖ρ₂ s (V₂ (V₁ x)) - V₂ (ρ₁ s (V₁ x))‖ ^ 2 : ℝ) : ℂ) =
        ⟪x, Ψ (star s * s) x⟫_ℂ - ⟪x, Φ₁ (star s * s) x⟫_ℂ := by
      rw [norm_sub_sq_complex]
      have hvu : ⟪V₂ (ρ₁ s (V₁ x)), ρ₂ s (V₂ (V₁ x))⟫_ℂ = ⟪x, Φ₁ (star s * s) x⟫_ℂ := by
        dsimp only [V₂, ρ₂]
        rw [inner_stinespringOp_stinespringRep, hΦ₂S s hs]
        dsimp only [V₁, ρ₁]
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          ← map_star, ← clm_mul_apply, ← map_mul, inner_stinespringOp_stinespringRep]
      have huv : ⟪ρ₂ s (V₂ (V₁ x)), V₂ (ρ₁ s (V₁ x))⟫_ℂ = ⟪x, Φ₁ (star s * s) x⟫_ℂ := by
        rw [← inner_conj_symm, hvu, hphi_ss, inner_conj_symm]
      have hvv : ⟪V₂ (ρ₁ s (V₁ x)), V₂ (ρ₁ s (V₁ x))⟫_ℂ = ⟪x, Φ₁ (star s * s) x⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply, hV₂_iso,
          one_apply_eq_self, hphi_ss]
      rw [huu2, hvu, huv, hvv]
      ring
    have hpsi_eq : ⟪x, Ψ (star s * s) x⟫_ℂ = φ₁ (star (s * a) * (s * a)) := by
      rw [← huu2, hx₂]
      dsimp only [V₂, ρ₂]
      rw [← clm_mul_apply, ← map_mul,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, ← clm_mul_apply, ← map_mul, inner_stinespringOp_stinespringRep, hΦ₂vec]
    have hpi_eq : ⟪π₀ s x, π₀ s x⟫_ℂ = φ₁ (star (s * a) * (s * a)) := by
      dsimp [x]
      rw [← clm_mul_apply, ← map_mul,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, ← clm_mul_apply, ← map_mul, hφ_vec]
    have hsum_zero : ‖ρ₁ s (V₁ x) - V₁ (π₀ s x)‖ ^ 2 +
        ‖ρ₂ s (V₂ (V₁ x)) - V₂ (ρ₁ s (V₁ x))‖ ^ 2 = 0 := by
      rw [← Complex.ofReal_inj]
      rw [Complex.ofReal_add, hstep1, hstep2, hpsi_eq, hpi_eq, Complex.ofReal_zero]
      ring
    have h1_zero : ρ₁ s (V₁ x) = V₁ (π₀ s x) :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        nlinarith [sq_nonneg (‖ρ₁ s (V₁ x) - V₁ (π₀ s x)‖),
          sq_nonneg (‖ρ₂ s (V₂ (V₁ x)) - V₂ (ρ₁ s (V₁ x))‖)])))
    have h2_zero : ρ₂ s (V₂ (V₁ x)) = V₂ (ρ₁ s (V₁ x)) :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        nlinarith [sq_nonneg (‖ρ₁ s (V₁ x) - V₁ (π₀ s x)‖),
          sq_nonneg (‖ρ₂ s (V₂ (V₁ x)) - V₂ (ρ₁ s (V₁ x))‖)])))
    refine ⟨?_, ?_⟩
    · rw [map_mul, clm_mul_apply, ← hx₁, h1_zero, ← clm_mul_apply, ← map_mul]
    · rw [map_mul, clm_mul_apply, ← hx₂, h2_zero, h1_zero, ← clm_mul_apply, ← map_mul]
  have hall : ∀ a : A, a ∈ ℬ :=
    forall_mem_of_one_mem_of_left_mul hS ℬ hℬ_closed hℬ_one hℬ_mul
  refine DFunLike.ext _ _ fun a ↦ ?_
  have ha := (hall a).1
  rw [← hφ_vec a, ← hΦ₁vec a, ← stinespring_apply_eq Φ₁ a ξ₀,
    ContinuousLinearMap.adjoint_inner_right]
  have ha' : ⟪V₁ ξ₀, ρ₁ a (V₁ ξ₀)⟫_ℂ = ⟪ξ₀, π₀ a ξ₀⟫_ℂ := by
    rw [ha, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply, hV₁_iso,
      one_apply_eq_self]
  exact ha'.symm

/-- **Antisymmetry of the dilation order**: when `S.cstarClosure = ⊤`, `φ ≤_D ψ` and `ψ ≤_D φ`
imply `φ = ψ`. -/
theorem dilationLe_antisymm.{u} {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {S : OperatorSubsystem A} (hS : S.cstarClosure = ⊤) {φ ψ : TauCeti.stateSpace A}
    (hφψ : DilationLe S φ ψ) (hψφ : DilationLe S ψ φ) :
    φ = ψ :=
  Subtype.ext (dilationLe_antisymm_aux.{u} hS (gnsRep φ.1 φ.2) (gnsVec φ.1 φ.2)
    (norm_gnsVec φ.1 φ.2) φ.1 ψ.1 (inner_gnsVec_gnsRep φ.1 φ.2) hφψ
    ((dilationLe_iff_forall_isStateRep.{u, u} S ψ φ).mp hψφ))

end PartialOrderProperties

section Theorem23

private lemma eq_of_proj_apply_eq_of_norm_eq {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    {P : K →L[ℂ] K} (hP_proj : IsStarProjection P)
    {z y : K} (hPz : P z = y) (hnorm : ‖z‖ = ‖y‖) : z = y := by
  have horth : ⟪z - y, y⟫_ℂ = 0 := by
    rw [← hPz, ← ContinuousLinearMap.adjoint_inner_left, hP_proj.isSelfAdjoint.adjoint_eq,
      map_sub, inner_sub_left, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      hP_proj.isIdempotentElem.eq, sub_self]
  have hsqc : ((‖z‖ ^ 2 : ℝ) : ℂ) = ((‖z - y‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, norm_sub_sq_complex z y]
    have hnorm_sq : ∀ w : K, ((‖w‖ ^ 2 : ℝ) : ℂ) = ⟪w, w⟫_ℂ := fun w ↦ by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hnorm_sq z, hnorm_sq y]
    have h0 : ⟪y, z - y⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
    calc ⟪z, z⟫_ℂ = ⟪(z - y) + y, (z - y) + y⟫_ℂ := by simp
      _ = ⟪z - y, z - y⟫_ℂ + ⟪z - y, y⟫_ℂ + ⟪y, z - y⟫_ℂ + ⟪y, y⟫_ℂ := by
          rw [inner_add_left, inner_add_right, inner_add_right]; ring
      _ = (⟪z, z⟫_ℂ - ⟪z, y⟫_ℂ - ⟪y, z⟫_ℂ + ⟪y, y⟫_ℂ) + ⟪y, y⟫_ℂ := by
          rw [horth, h0, add_zero, add_zero, inner_sub_left, inner_sub_right, inner_sub_right]
          ring
  have hsq : ‖z‖ ^ 2 = ‖z - y‖ ^ 2 + ‖y‖ ^ 2 := Complex.ofReal_inj.mp hsqc
  rw [hnorm] at hsq
  have hdiff : ‖z - y‖ ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))

/-- **Stinespring uniqueness on generating operator subsystems**: if `(π, H, ξ)` is a cyclic
representation of `A`, `S.cstarClosure = ⊤`, and `Φ : A →CP (H →L[ℂ] H)` is a UCP map agreeing
with `π` on `S` and having the same vector functional at `ξ`, then `Φ = π` on all of `A`. -/
theorem eq_rep_of_ucp_eq_on_cstarClosure_eq_top
    {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : OperatorSubsystem A} (hS : S.cstarClosure = ⊤)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (hcyc : DenseRange (fun a : A ↦ π a ξ))
    (Φ : A →CP (H →L[ℂ] H)) (hΦ1 : Φ 1 = 1) (hΦS : ∀ s ∈ S, Φ s = π s)
    (hvec : ∀ a : A, ⟪ξ, Φ a ξ⟫_ℂ = ⟪ξ, π a ξ⟫_ℂ) (a : A) :
    Φ a = π a := by
  let K := Φ.StinespringSpace
  let ρ := Φ.stinespringRep
  let V := Φ.stinespringOp
  have hV_iso : V.adjoint.comp V = 1 := by
    rw [Φ.stinespringOp_adjoint_comp_self, hΦ1]
  let ω : A →ₚ[ℂ] ℂ :=
    PositiveLinearMap.mk₀
      { toFun := fun b ↦ ⟪ξ, π b ξ⟫_ℂ
        map_add' := fun b₁ b₂ ↦ by simp
        map_smul' := fun c b ↦ by simp }
      fun b hb ↦
        (ContinuousLinearMap.nonneg_iff_isPositive.mp (map_nonneg π hb)).inner_nonneg_right ξ
  have hω_apply : ∀ b : A, ω b = ⟪ξ, π b ξ⟫_ℂ := fun _ ↦ rfl
  have hω_K : ∀ b : A, ⟪V ξ, ρ b (V ξ)⟫_ℂ = ω b := fun b ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right, stinespring_apply_eq Φ b ξ, hvec b, hω_apply b]
  let U₁ : ω.GNS ≃ₗᵢ[ℂ] H := ω.gnsEquiv π.toNonUnitalStarAlgHom ξ hcyc (fun b ↦ (hω_apply b).symm)
  obtain ⟨V₂, hV₂_iso, hV₂_vec, hV₂_int, _, _⟩ :=
    exists_gns_isometry_intertwining ω ρ (V ξ) hω_K
  let U₁inv : H →L[ℂ] ω.GNS := U₁.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let W : H →L[ℂ] K := V₂.comp U₁inv
  have hW_iso : W.adjoint.comp W = 1 := by
    have hU₁_adj : U₁inv.adjoint = U₁.toContinuousLinearEquiv.toContinuousLinearMap := by
      rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
      intro x y
      exact U₁.inner_map_eq_flip x y
    rw [ContinuousLinearMap.adjoint_comp, hU₁_adj, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc V₂.adjoint, hV₂_iso, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp]
    ext x; simp [U₁inv]
  have hW_apply : ∀ b : A, W (π b ξ) = ρ b (V ξ) := fun b ↦ by
    have h1 : U₁inv (π b ξ) = ω.gnsStarAlgHom b ω.gnsVector := by
      change U₁.symm (π b ξ) = ω.gnsStarAlgHom b ω.gnsVector
      rw [← ω.gnsEquiv_symm_apply_self π ξ hcyc (fun x ↦ (hω_apply x).symm),
        ← ω.gnsEquiv_symm_intertwines_unital π ξ hcyc (fun x ↦ (hω_apply x).symm) b ξ]
    rw [ContinuousLinearMap.comp_apply, h1, ← ContinuousLinearMap.comp_apply, hV₂_int b,
      ContinuousLinearMap.comp_apply, hV₂_vec]
  have hW_int : ∀ b : A, W.comp (π b) = (ρ b).comp W := fun b ↦ by
    refine ContinuousLinearMap.ext fun y ↦ hcyc.induction_on y
      (isClosed_eq (W.comp (π b)).continuous ((ρ b).comp W).continuous) fun c ↦ ?_
    calc (W.comp (π b)) (π c ξ) = W (π (b * c) ξ) := by
          rw [ContinuousLinearMap.comp_apply, ← mul_apply_eq_comp, ← map_mul]
      _ = ρ (b * c) (V ξ) := hW_apply (b * c)
      _ = ρ b (ρ c (V ξ)) := by rw [map_mul, mul_apply_eq_comp]
      _ = ((ρ b).comp W) (π c ξ) := by rw [ContinuousLinearMap.comp_apply, hW_apply c]
  let 𝒩 : Submodule ℂ A :=
    { carrier := {b : A | V (π b ξ) = W (π b ξ)}
      add_mem' := fun {b₁ b₂} hb₁ hb₂ ↦ by
        simp only [Set.mem_ofPred_eq, map_add, add_apply] at hb₁ hb₂ ⊢
        rw [hb₁, hb₂]
      zero_mem' := by simp
      smul_mem' := fun c {b} hb ↦ by
        simp only [Set.mem_ofPred_eq, map_smul, smul_apply] at hb ⊢
        rw [hb] }
  have h𝒩_closed : IsClosed (𝒩 : Set A) := by
    have h1_cont : Continuous (fun b : A ↦ V (π b ξ)) :=
      V.continuous.comp ((ContinuousLinearMap.apply ℂ H ξ).continuous.comp
        π.toNonUnitalStarAlgHom.toContinuousLinearMap.continuous)
    have h2_cont : Continuous (fun b : A ↦ W (π b ξ)) :=
      W.continuous.comp ((ContinuousLinearMap.apply ℂ H ξ).continuous.comp
        π.toNonUnitalStarAlgHom.toContinuousLinearMap.continuous)
    exact isClosed_eq h1_cont h2_cont
  have h𝒩_one : (1 : A) ∈ 𝒩 := by
    change V (π 1 ξ) = W (π 1 ξ)
    have h1 := (hW_apply 1).symm
    simp only [map_one, one_apply_eq_self] at h1 ⊢
    exact h1
  let P : K →L[ℂ] K := V.comp V.adjoint
  have hP_proj : IsStarProjection P :=
    { isSelfAdjoint := by
        rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.adjoint_adjoint]
      isIdempotentElem := by
        rw [IsIdempotentElem, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc,
          ← ContinuousLinearMap.comp_assoc V.adjoint, hV_iso, ContinuousLinearMap.one_def,
          ContinuousLinearMap.id_comp] }
  have h𝒩_mul : ∀ s ∈ S, ∀ b ∈ 𝒩, s * b ∈ 𝒩 := by
    intro s hs b hb
    have hWb : W (π b ξ) = V (π b ξ) := hb.symm
    have hPz : P (W (π (s * b) ξ)) = V (π (s * b) ξ) := by
      calc P (W (π (s * b) ξ))
        _ = P (W (π s (π b ξ))) := by rw [map_mul, mul_apply_eq_comp]
        _ = P ((W.comp (π s)) (π b ξ)) := rfl
        _ = P (((ρ s).comp W) (π b ξ)) := by rw [hW_int s]
        _ = P (ρ s (W (π b ξ))) := rfl
        _ = P (ρ s (V (π b ξ))) := by rw [hWb]
        _ = V (V.adjoint (ρ s (V (π b ξ)))) := rfl
        _ = V (Φ s (π b ξ)) := by rw [stinespring_apply_eq]
        _ = V (π s (π b ξ)) := by rw [hΦS s hs]
        _ = V (π (s * b) ξ) := by rw [map_mul, mul_apply_eq_comp]
    have hnorm : ‖W (π (s * b) ξ)‖ = ‖V (π (s * b) ξ)‖ := by
      rw [norm_apply_eq_of_adjoint_comp_self hW_iso, norm_apply_eq_of_adjoint_comp_self hV_iso]
    exact (eq_of_proj_apply_eq_of_norm_eq hP_proj hPz hnorm).symm
  have hall : ∀ b : A, b ∈ 𝒩 :=
    forall_mem_of_one_mem_of_left_mul hS 𝒩 h𝒩_closed h𝒩_one h𝒩_mul
  have hVW : V = W :=
    ContinuousLinearMap.ext fun y ↦ hcyc.induction_on y
      (isClosed_eq V.continuous W.continuous) fun b ↦ hall b
  rw [← Φ.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp a]
  change V.adjoint.comp ((ρ a).comp V) = π a
  rw [hVW, ← hW_int a, ← ContinuousLinearMap.comp_assoc, hW_iso, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp]

/-- **Characterization of $\preceq_{\mathrm{D}}$-maximal states via UEP**: when
`S.cstarClosure = ⊤`, a state `φ ∈ TauCeti.stateSpace A` is maximal in `DilationLe S` if and
only if its GNS representation `gnsRep φ.1 φ.2` has the unique extension property with respect to
`S`. -/
theorem isMaximal_dilationLe_iff_hasUEP
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {S : OperatorSubsystem A} (hS : S.cstarClosure = ⊤)
    (φ : TauCeti.stateSpace A) :
    IsMaximal (DilationLe S) φ ↔ HasUEP S (gnsRep φ.1 φ.2) := by
  refine ⟨fun hmax Φ hΦ1 hΦS a ↦ ?_, fun huep ψ hD ↦ ?_⟩
  · let ψ_val := vectorFunctional Φ (gnsVec φ.1 φ.2)
    have hψ_mem : ψ_val ∈ TauCeti.stateSpace A :=
      vectorFunctional_mem_stateSpace Φ (gnsVec φ.1 φ.2) hΦ1 (norm_gnsVec φ.1 φ.2)
    have hD : DilationLe S φ ⟨ψ_val, hψ_mem⟩ :=
      ⟨Φ, hΦ1, hΦS, fun b ↦ rfl⟩
    have hψ_eq : (⟨ψ_val, hψ_mem⟩ : TauCeti.stateSpace A) = φ := hmax ⟨ψ_val, hψ_mem⟩ hD
    have hvec : ∀ b : A, ⟪gnsVec φ.1 φ.2, Φ b (gnsVec φ.1 φ.2)⟫_ℂ =
        ⟪gnsVec φ.1 φ.2, gnsRep φ.1 φ.2 b (gnsVec φ.1 φ.2)⟫_ℂ := fun b ↦ by
      have hb := DFunLike.congr_fun (congrArg Subtype.val hψ_eq) b
      rw [inner_gnsVec_gnsRep]
      exact hb
    exact eq_rep_of_ucp_eq_on_cstarClosure_eq_top hS (gnsRep φ.1 φ.2) (gnsVec φ.1 φ.2)
      (denseRange_gnsRep_gnsVec φ.1 φ.2) Φ hΦ1 hΦS hvec a
  · obtain ⟨Φ, hΦ1, hΦS, hΦvec⟩ := hD
    have hΦ_eq : ∀ a : A, Φ a = gnsRep φ.1 φ.2 a := huep Φ hΦ1 hΦS
    refine Subtype.ext (DFunLike.ext _ _ fun a ↦ ?_)
    rw [← hΦvec a, hΦ_eq a, inner_gnsVec_gnsRep]

end Theorem23

/-! ### Concrete Non-Vacuity Witness -/

section NonVacuityWitness

private lemma cstarMatrix_fin_two_one_eq :
    (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) =
      CStarMatrix.stdBasis 0 0 + CStarMatrix.stdBasis 1 1 := by
  rw [CStarMatrix.one_eq_sum_stdBasis, Fin.sum_univ_two]

private lemma cstarMatrix_fin_two_eq (M : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    M = M 0 0 • CStarMatrix.stdBasis 0 0 + M 0 1 • CStarMatrix.stdBasis 0 1 +
      M 1 0 • CStarMatrix.stdBasis 1 0 + M 1 1 • CStarMatrix.stdBasis 1 1 := by
  nth_rw 1 [CStarMatrix.matrix_eq_sum_stdBasis M]
  simp only [Fin.sum_univ_two]
  abel

/-- Concrete non-vacuity witness on `CStarMatrix (Fin 2) (Fin 2) ℂ` and the $2 \times 2$ Toeplitz
operator subsystem `OperatorSubsystem.toeplitzFinTwo`: the $(0, 0)$ coordinate state `φ₀` is a
pure state that is maximal in `DilationLe OperatorSubsystem.toeplitzFinTwo`, and its GNS
representation has UEP and is a boundary representation for `OperatorSubsystem.toeplitzFinTwo`. -/
theorem exists_toeplitzFinTwo_boundaryRep_witness :
    ∃ (φ₀ : WeakDual ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ))
      (hφ₀ : φ₀ ∈ TauCeti.stateSpace (CStarMatrix (Fin 2) (Fin 2) ℂ)),
      (∀ M : CStarMatrix (Fin 2) (Fin 2) ℂ, φ₀ M = M 0 0) ∧
      φ₀ ∈ Set.extremePoints ℝ (TauCeti.stateSpace (CStarMatrix (Fin 2) (Fin 2) ℂ)) ∧
      IsMaximal (DilationLe OperatorSubsystem.toeplitzFinTwo) ⟨φ₀, hφ₀⟩ ∧
      HasUEP OperatorSubsystem.toeplitzFinTwo (gnsRep φ₀ hφ₀) ∧
      IsBoundaryRep OperatorSubsystem.toeplitzFinTwo (gnsRep φ₀ hφ₀) := by
  let M₂ := CStarMatrix (Fin 2) (Fin 2) ℂ
  let T₂ := OperatorSubsystem.toeplitzFinTwo
  let eval00 : M₂ →ₗ[ℂ] ℂ :=
    { toFun := fun M ↦ M 0 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let φ₀ : WeakDual ℂ M₂ :=
    StrongDual.toWeakDual (eval00.mkContinuous 1 fun M ↦ by
      rw [one_mul]
      exact CStarMatrix.norm_entry_le_norm (M := M) (i := 0) (j := 0))
  have hφ₀_eval : ∀ M : M₂, φ₀ M = M 0 0 := fun _ ↦ rfl
  have hφ₀ : φ₀ ∈ TauCeti.stateSpace M₂ := by
    rw [TauCeti.mem_stateSpace_iff_map_one]
    refine ⟨fun M hM ↦ ?_, ?_⟩
    · rw [hφ₀_eval M]
      exact CStarMatrix.nonneg_diag_of_nonneg hM 0
    · rw [hφ₀_eval 1]
      rw [CStarMatrix.one_apply]
      simp
  have hstate_stdBasis : ∀ (ψ : WeakDual ℂ M₂) (hψ : ψ ∈ TauCeti.stateSpace M₂),
      ψ (CStarMatrix.stdBasis 0 0) = 1 →
      ψ (CStarMatrix.stdBasis 1 1) = 0 ∧
      ψ (CStarMatrix.stdBasis 0 1) = 0 ∧
      ψ (CStarMatrix.stdBasis 1 0) = 0 := by
    intro ψ hψ h00
    have h11 : ψ (CStarMatrix.stdBasis 1 1) = 0 := by
      have h1 : ψ 1 = 1 := TauCeti.map_one_of_mem_stateSpace hψ
      rw [cstarMatrix_fin_two_one_eq, map_add, h00] at h1
      exact add_eq_left.mp h1
    let ω := TauCeti.stateToPositiveLinearMap ψ hψ
    have h10 : ψ (CStarMatrix.stdBasis 1 0) = 0 := by
      have hcs := PositiveLinearMap.norm_map_star_mul_sq_le ω
        (CStarMatrix.stdBasis (1 : Fin 2) 1) (CStarMatrix.stdBasis 1 0)
      have hmul1 : star (CStarMatrix.stdBasis (1 : Fin 2) 1) * CStarMatrix.stdBasis 1 0 =
          CStarMatrix.stdBasis 1 0 := by simp
      have hmul2 : star (CStarMatrix.stdBasis (1 : Fin 2) 1) * CStarMatrix.stdBasis 1 1 =
          CStarMatrix.stdBasis 1 1 := by simp
      rw [hmul1, hmul2] at hcs
      change ‖ψ (CStarMatrix.stdBasis 1 0)‖ ^ 2 ≤ ‖ψ (CStarMatrix.stdBasis 1 1)‖ * _ at hcs
      rw [h11, norm_zero, zero_mul] at hcs
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))
    have h01 : ψ (CStarMatrix.stdBasis 0 1) = 0 := by
      have hcs := PositiveLinearMap.norm_map_mul_star_sq_le ω
        (CStarMatrix.stdBasis (0 : Fin 2) 1) (CStarMatrix.stdBasis 1 1)
      have hmul1 : CStarMatrix.stdBasis (0 : Fin 2) 1 * star (CStarMatrix.stdBasis 1 1) =
          CStarMatrix.stdBasis 0 1 := by simp
      have hmul2 : CStarMatrix.stdBasis (1 : Fin 2) 1 * star (CStarMatrix.stdBasis 1 1) =
          CStarMatrix.stdBasis 1 1 := by simp
      rw [hmul1, hmul2] at hcs
      change ‖ψ (CStarMatrix.stdBasis 0 1)‖ ^ 2 ≤ _ * ‖ψ (CStarMatrix.stdBasis 1 1)‖ at hcs
      rw [h11, norm_zero, mul_zero] at hcs
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))
    exact ⟨h11, h01, h10⟩
  have hφ₀_pure : φ₀ ∈ Set.extremePoints ℝ (TauCeti.stateSpace M₂) := by
    refine ⟨hφ₀, fun φ₁ hφ₁ φ₂ hφ₂ ⟨u, v, hu, hv, huv, hcomb⟩ ↦ ?_⟩
    have hbound : ∀ (ψ : WeakDual ℂ M₂) (hψ : ψ ∈ TauCeti.stateSpace M₂),
        0 ≤ (ψ (CStarMatrix.stdBasis 0 0)).re ∧
        (ψ (CStarMatrix.stdBasis 0 0)).re ≤ 1 ∧
        (ψ (CStarMatrix.stdBasis 0 0)).im = 0 := fun ψ hψ ↦ by
      have h0 := TauCeti.map_nonneg_of_mem_stateSpace hψ
        (CStarMatrix.stdBasis_diag_nonneg (0 : Fin 2))
      have h1 := TauCeti.map_nonneg_of_mem_stateSpace hψ
        (CStarMatrix.stdBasis_diag_nonneg (1 : Fin 2))
      have hsum : ψ (CStarMatrix.stdBasis 0 0) + ψ (CStarMatrix.stdBasis 1 1) = 1 := by
        rw [← map_add, ← cstarMatrix_fin_two_one_eq, TauCeti.map_one_of_mem_stateSpace hψ]
      have h0c := Complex.nonneg_iff.mp h0
      have h1c := Complex.nonneg_iff.mp h1
      have hre : (ψ (CStarMatrix.stdBasis 0 0)).re + (ψ (CStarMatrix.stdBasis 1 1)).re = 1 := by
        simpa using congrArg Complex.re hsum
      exact ⟨h0c.1, by linarith [h1c.1], h0c.2.symm⟩
    obtain ⟨h1_ge, h1_le, h1_im⟩ := hbound φ₁ hφ₁
    obtain ⟨h2_ge, h2_le, h2_im⟩ := hbound φ₂ hφ₂
    have hcomb_re : u * (φ₁ (CStarMatrix.stdBasis 0 0)).re +
        v * (φ₂ (CStarMatrix.stdBasis 0 0)).re = 1 := by
      have happ := congrArg Complex.re (DFunLike.congr_fun hcomb (CStarMatrix.stdBasis 0 0))
      have happ1 : (u • φ₁ + v • φ₂) (CStarMatrix.stdBasis 0 0) =
          u • φ₁ (CStarMatrix.stdBasis 0 0) + v • φ₂ (CStarMatrix.stdBasis 0 0) := rfl
      rw [happ1] at happ
      simpa [hφ₀_eval] using happ
    have h1_re : (φ₁ (CStarMatrix.stdBasis 0 0)).re = 1 := by nlinarith
    have h1_00 : φ₁ (CStarMatrix.stdBasis 0 0) = 1 := Complex.ext h1_re h1_im
    obtain ⟨h1_11, h1_01, h1_10⟩ := hstate_stdBasis φ₁ hφ₁ h1_00
    refine DFunLike.ext _ _ fun M ↦ ?_
    calc φ₁ M = φ₁ (M 0 0 • CStarMatrix.stdBasis 0 0 + M 0 1 • CStarMatrix.stdBasis 0 1 +
          M 1 0 • CStarMatrix.stdBasis 1 0 + M 1 1 • CStarMatrix.stdBasis 1 1) := by
          rw [← cstarMatrix_fin_two_eq M]
      _ = M 0 0 := by simp [h1_00, h1_01, h1_10, h1_11]
      _ = φ₀ M := (hφ₀_eval M).symm
  have hirr : (gnsRep φ₀ hφ₀).IsIrreducible :=
    (TauCeti.mem_extremePoints_stateSpace_iff_isIrreducible hφ₀).mp hφ₀_pure
  have huep : HasUEP T₂ (gnsRep φ₀ hφ₀) := by
    intro Φ hΦ1 hΦS M
    let π := gnsRep φ₀ hφ₀
    have h01_mem : CStarMatrix.stdBasis (0 : Fin 2) 1 ∈ T₂ := by
      rw [OperatorSubsystem.mem_toeplitzFinTwo]; simp
    have h10_mem : CStarMatrix.stdBasis (1 : Fin 2) 0 ∈ T₂ := by
      rw [OperatorSubsystem.mem_toeplitzFinTwo]; simp
    have h01 : Φ (CStarMatrix.stdBasis 0 1) = π (CStarMatrix.stdBasis 0 1) := hΦS _ h01_mem
    have h10 : Φ (CStarMatrix.stdBasis 1 0) = π (CStarMatrix.stdBasis 1 0) := hΦS _ h10_mem
    have hle11 : π (CStarMatrix.stdBasis 1 1) ≤ Φ (CStarMatrix.stdBasis 1 1) := by
      have hks := Φ.star_map_mul_map_le hΦ1 (CStarMatrix.stdBasis 0 1)
      have hmul : star (CStarMatrix.stdBasis (0 : Fin 2) 1) * CStarMatrix.stdBasis 0 1 =
          CStarMatrix.stdBasis 1 1 := by simp
      rw [h01, ← map_star, ← map_mul, hmul] at hks
      exact hks
    have hle00 : π (CStarMatrix.stdBasis 0 0) ≤ Φ (CStarMatrix.stdBasis 0 0) := by
      have hks := Φ.star_map_mul_map_le hΦ1 (CStarMatrix.stdBasis 1 0)
      have hmul : star (CStarMatrix.stdBasis (1 : Fin 2) 0) * CStarMatrix.stdBasis 1 0 =
          CStarMatrix.stdBasis 0 0 := by simp
      rw [h10, ← map_star, ← map_mul, hmul] at hks
      exact hks
    have hsum : π (CStarMatrix.stdBasis 0 0) + π (CStarMatrix.stdBasis 1 1) =
        Φ (CStarMatrix.stdBasis 0 0) + Φ (CStarMatrix.stdBasis 1 1) := by
      rw [← map_add, ← map_add, ← cstarMatrix_fin_two_one_eq, map_one, hΦ1]
    have h00 : Φ (CStarMatrix.stdBasis 0 0) = π (CStarMatrix.stdBasis 0 0) := by
      refine le_antisymm ?_ hle00
      have h1 : Φ (CStarMatrix.stdBasis 0 0) + π (CStarMatrix.stdBasis 1 1) ≤
          Φ (CStarMatrix.stdBasis 0 0) + Φ (CStarMatrix.stdBasis 1 1) :=
        add_le_add_right hle11 _
      rw [← hsum] at h1
      exact le_of_add_le_add_right h1
    have h11 : Φ (CStarMatrix.stdBasis 1 1) = π (CStarMatrix.stdBasis 1 1) := by
      refine le_antisymm ?_ hle11
      have h1 : π (CStarMatrix.stdBasis 0 0) + Φ (CStarMatrix.stdBasis 1 1) ≤
          Φ (CStarMatrix.stdBasis 0 0) + Φ (CStarMatrix.stdBasis 1 1) :=
        add_le_add_left hle00 _
      rw [← hsum] at h1
      exact le_of_add_le_add_left h1
    calc Φ M = Φ (M 0 0 • CStarMatrix.stdBasis 0 0 + M 0 1 • CStarMatrix.stdBasis 0 1 +
          M 1 0 • CStarMatrix.stdBasis 1 0 + M 1 1 • CStarMatrix.stdBasis 1 1) := by
          rw [← cstarMatrix_fin_two_eq M]
      _ = M 0 0 • π (CStarMatrix.stdBasis 0 0) + M 0 1 • π (CStarMatrix.stdBasis 0 1) +
          M 1 0 • π (CStarMatrix.stdBasis 1 0) + M 1 1 • π (CStarMatrix.stdBasis 1 1) := by
          simp only [map_add, map_smul, h00, h01, h10, h11]
      _ = π (M 0 0 • CStarMatrix.stdBasis 0 0 + M 0 1 • CStarMatrix.stdBasis 0 1 +
          M 1 0 • CStarMatrix.stdBasis 1 0 + M 1 1 • CStarMatrix.stdBasis 1 1) := by
          simp only [map_add, map_smul]
      _ = π M := by rw [← cstarMatrix_fin_two_eq M]
  have hT₂ : T₂.cstarClosure = ⊤ :=
    OperatorSubsystem.cstarClosure_eq_top_of_adjoin_eq_top
      (OperatorSubsystem.adjoin_eq_top_of_spanMul_eq_top
        OperatorSubsystem.spanMul_two_toeplitzFinTwo)
  have hmax : IsMaximal (DilationLe T₂) ⟨φ₀, hφ₀⟩ :=
    (isMaximal_dilationLe_iff_hasUEP hT₂ ⟨φ₀, hφ₀⟩).mpr huep
  exact ⟨φ₀, hφ₀, hφ₀_eval, hφ₀_pure, hmax, huep, ⟨hirr, huep⟩⟩

end NonVacuityWitness

end Papers.arxiv_2608_17868
