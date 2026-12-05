module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Cohen, Itay Cohen, "Wide Replacement
   Products Meet Gray Codes: Toward Optimal Small-Bias Sets", lipics-ccc-2026-21, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2026.21. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Expander.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Core Definitions for the Wide Replacement Product Framework

This module formalizes the state space, subspace decomposition, local invertibility of rotation
maps, and the linear operators `H̃`, `Ġᵢ`, `Π`, `σ̂`, and `Ŵ` from Section 4 of Cohen and Cohen
(LIPIcs CCC 2026), *Wide Replacement Products Meet Gray Codes: Toward Optimal Small-Bias Sets*.

## Main definitions

* `Papers.lipics_ccc_2026_21.IsLocallyInvertible`: local invertibility of a `Cslib.RotationMap`.
* `Papers.lipics_ccc_2026_21.cayleyRotationMap`: symmetric Cayley multigraph on `Fin s → Λ`.
* `Papers.lipics_ccc_2026_21.WideSpace`: the Euclidean function space `X = ℝ^{V × Λ^s}`.
* `Papers.lipics_ccc_2026_21.subspacePerpS`, `subspacePar`, `subspacePerp`, `subspaceParS`,
  `subspacePerpSG`, `subspacePMPerp`, `subspaceWithoutPair`: the subspaces `V_S^⫫`, `V^‖`, `V^⊥`,
  `V_S^‖`, `V_S^⊥`, `V_{S ± i}^⊥`, and `V_{-{σ, σ'}}^⫫`.
* `Papers.lipics_ccc_2026_21.opH`, `opG`, `opPi`, `biasOf`, `letterOp`, `wordOp`: Definitions
  3–5 and the word-to-operator correspondence `σ̂ = Π Ġ_σ H̃`, `Ŵ`.
-/

public section

namespace Papers.lipics_ccc_2026_21

open Finset
open scoped BigOperators

section LocalInvertibility

variable {V Λ : Type*}

/-- A rotation map `G : Cslib.RotationMap V Λ` is **locally invertible** (Section 4) if the
outgoing edge label `(G.rot (g, x)).2` depends only on `x`, not on the vertex `g`. -/
def IsLocallyInvertible (G : Cslib.RotationMap V Λ) : Prop :=
  ∃ φ : Λ → Λ, ∀ (g : V) (x : Λ), (G.rot (g, x)).2 = φ x

theorem isLocallyInvertible_iff (G : Cslib.RotationMap V Λ) :
    IsLocallyInvertible G ↔ ∃ φ : Λ → Λ, ∀ (g : V) (x : Λ), (G.rot (g, x)).2 = φ x :=
  Iff.rfl

/-- If `G` is locally invertible with label map `φ` and `V` is nonempty, then `φ` is involutive. -/
theorem IsLocallyInvertible.phi_involutive [Nonempty V] {G : Cslib.RotationMap V Λ} {φ : Λ → Λ}
    (hφ : ∀ (g : V) (x : Λ), (G.rot (g, x)).2 = φ x) :
    Function.Involutive φ := by
  intro x
  obtain ⟨g⟩ := ‹Nonempty V›
  have hrot : (G.rot (G.rot (g, x))).2 = x := congrArg Prod.snd (G.rot_rot (g, x))
  have h1 : G.rot (g, x) = ((G.rot (g, x)).1, φ x) := Prod.ext rfl (hφ g x)
  rw [h1, hφ] at hrot
  exact hrot

/-- If `G` is locally invertible with label map `φ`, then for each fixed label `x`, the neighbor
map `g ↦ G.neighbor g x` is a bijection on `V` (with inverse `h ↦ G.neighbor h (φ x)`). -/
theorem IsLocallyInvertible.neighbor_bijective {G : Cslib.RotationMap V Λ} {φ : Λ → Λ}
    (hφ : ∀ (g : V) (x : Λ), (G.rot (g, x)).2 = φ x) (x : Λ) :
    Function.Bijective (fun g : V ↦ G.neighbor g x) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun h ↦ G.neighbor h (φ x), ?_, ?_⟩
  · intro g
    have hrot : (G.rot (G.rot (g, x))).1 = g := congrArg Prod.fst (G.rot_rot (g, x))
    have h1 : G.rot (g, x) = (G.neighbor g x, φ x) := Prod.ext rfl (hφ g x)
    rw [h1] at hrot
    exact hrot
  · intro h
    have : Nonempty V := ⟨h⟩
    have hinv : φ (φ x) = x := IsLocallyInvertible.phi_involutive hφ x
    have hrot : (G.rot (G.rot (h, φ x))).1 = h := congrArg Prod.fst (G.rot_rot (h, φ x))
    have h1 : G.rot (h, φ x) = (G.neighbor h (φ x), x) := by
      refine Prod.ext rfl ?_
      rw [hφ h (φ x), hinv]
    rw [h1] at hrot
    exact hrot

end LocalInvertibility

section CayleyGraph

/-- A symmetric Cayley multigraph `Cay(Λ^s, gen)` presented as a `Cslib.RotationMap`.
The `j`-th edge at `x : Fin s → Λ` goes to `x + gen j`, returning along `inv j` where
`gen (inv j) = -gen j`. -/
def cayleyRotationMap {Λ ι : Type*} [AddGroup Λ] {s : ℕ}
    (gen : ι → Fin s → Λ) (inv : ι → ι) (hinv : Function.Involutive inv)
    (hneg : ∀ j, gen (inv j) = -gen j) :
    Cslib.RotationMap (Fin s → Λ) ι where
  rot p := (p.1 + gen p.2, inv p.2)
  rot_involutive p := by
    ext1
    · change p.1 + gen p.2 + gen (inv p.2) = p.1
      rw [hneg, add_neg_cancel_right]
    · exact hinv p.2

@[simp]
theorem cayleyRotationMap_neighbor {Λ ι : Type*} [AddGroup Λ] {s : ℕ}
    (gen : ι → Fin s → Λ) (inv : ι → ι) (hinv : Function.Involutive inv)
    (hneg : ∀ j, gen (inv j) = -gen j) (x : Fin s → Λ) (j : ι) :
    (cayleyRotationMap gen inv hinv hneg).neighbor x j = x + gen j := by
  rfl

end CayleyGraph

section SpaceAndSubspaces

variable {V Λ : Type*} {s : ℕ}

/-- The real Euclidean function space `X = ℝ^{V × Λ^s} ≅ V_1 ⊗ ⋯ ⊗ V_s ⊗ W` (Equation (9)),
equipped with the standard Euclidean inner product. -/
abbrev WideSpace (V Λ : Type*) (s : ℕ) :=
  EuclideanSpace ℝ (V × (Fin s → Λ))

/-- The subspace `V_S^⫫ = V_S ⊗ W` (Equation (10)): functions `f : V × Λ^s → ℝ` that are
constant in each coordinate `i ∉ S` and sum to `0` over each coordinate `i ∈ S`. -/
def subspacePerpS (V Λ : Type*) (s : ℕ) [Fintype Λ]
    (S : Finset (Fin s)) : Submodule ℝ (WideSpace V Λ s) where
  carrier := {f | (∀ i ∉ S, ∀ g x a, f (g, Function.update x i a) = f (g, x)) ∧
                  (∀ i ∈ S, ∀ g x, ∑ a : Λ, f (g, Function.update x i a) = 0)}
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    refine ⟨fun i hi g x a ↦ ?_, fun i hi g x ↦ ?_⟩
    · simp only [PiLp.add_apply, hf₁.1 i hi g x a, hf₂.1 i hi g x a]
    · simp only [PiLp.add_apply, Finset.sum_add_distrib, hf₁.2 i hi g x, hf₂.2 i hi g x, add_zero]
  zero_mem' := ⟨fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ by simp⟩
  smul_mem' c {f} hf := by
    refine ⟨fun i hi g x a ↦ ?_, fun i hi g x ↦ ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul, hf.1 i hi g x a]
    · simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf.2 i hi g x, mul_zero]

theorem mem_subspacePerpS_iff [Fintype Λ] {S : Finset (Fin s)}
    {f : WideSpace V Λ s} :
    f ∈ subspacePerpS V Λ s S ↔
      (∀ i ∉ S, ∀ g x a, f (g, Function.update x i a) = f (g, x)) ∧
      (∀ i ∈ S, ∀ g x, ∑ a : Λ, f (g, Function.update x i a) = 0) := by
  rfl

/-- The `G`-parallel subspace `V^‖ = V^{⊗ s} ⊗ W^‖` (Equation (11)): functions independent of the
`V(G)` coordinate. -/
def subspacePar (V Λ : Type*) (s : ℕ) : Submodule ℝ (WideSpace V Λ s) where
  carrier := {f | ∀ g₁ g₂ x, f (g₁, x) = f (g₂, x)}
  add_mem' {f₁ f₂} hf₁ hf₂ g₁ g₂ x := by
    simp only [PiLp.add_apply, hf₁ g₁ g₂ x, hf₂ g₁ g₂ x]
  zero_mem' _ _ _ := rfl
  smul_mem' c {f} hf g₁ g₂ x := by
    simp only [PiLp.smul_apply, smul_eq_mul, hf g₁ g₂ x]

theorem mem_subspacePar_iff {f : WideSpace V Λ s} :
    f ∈ subspacePar V Λ s ↔ ∀ g₁ g₂ x, f (g₁, x) = f (g₂, x) := by
  rfl

/-- The `G`-perpendicular subspace `V^⊥ = V^{⊗ s} ⊗ W^⊥` (Equation (11)): functions summing to `0`
over `V(G)` for every `x ∈ Λ^s`. -/
def subspacePerp (V Λ : Type*) (s : ℕ) [Fintype V] : Submodule ℝ (WideSpace V Λ s) where
  carrier := {f | ∀ x, ∑ g : V, f (g, x) = 0}
  add_mem' {f₁ f₂} hf₁ hf₂ x := by
    simp only [PiLp.add_apply, Finset.sum_add_distrib, hf₁ x, hf₂ x, add_zero]
  zero_mem' _ := by simp
  smul_mem' c {f} hf x := by
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf x, mul_zero]

theorem mem_subspacePerp_iff [Fintype V] {f : WideSpace V Λ s} :
    f ∈ subspacePerp V Λ s ↔ ∀ x, ∑ g : V, f (g, x) = 0 := by
  rfl

/-- The subspace `V_S^‖ = V_S ⊗ W^‖` (Equation (10)). -/
def subspaceParS (V Λ : Type*) (s : ℕ) [Fintype Λ]
    (S : Finset (Fin s)) : Submodule ℝ (WideSpace V Λ s) :=
  subspacePerpS V Λ s S ⊓ subspacePar V Λ s

theorem mem_subspaceParS_iff [Fintype Λ] {S : Finset (Fin s)}
    {f : WideSpace V Λ s} :
    f ∈ subspaceParS V Λ s S ↔ f ∈ subspacePerpS V Λ s S ∧ f ∈ subspacePar V Λ s := by
  rfl

/-- The subspace `V_S^⊥ = V_S ⊗ W^⊥` (Equation (10)). -/
def subspacePerpSG (V Λ : Type*) (s : ℕ) [Fintype V] [Fintype Λ]
    (S : Finset (Fin s)) : Submodule ℝ (WideSpace V Λ s) :=
  subspacePerpS V Λ s S ⊓ subspacePerp V Λ s

theorem mem_subspacePerpSG_iff [Fintype V] [Fintype Λ] {S : Finset (Fin s)}
    {f : WideSpace V Λ s} :
    f ∈ subspacePerpSG V Λ s S ↔ f ∈ subspacePerpS V Λ s S ∧ f ∈ subspacePerp V Λ s := by
  rfl

/-- The combined subspace `V_{S ± i}^⫫ = V_{S \ {i}}^⫫ ⊕ V_{S ∪ {i}}^⫫` (Section 4.4). -/
def subspacePMPerp (V Λ : Type*) (s : ℕ) [Fintype Λ]
    (S : Finset (Fin s)) (i : Fin s) : Submodule ℝ (WideSpace V Λ s) :=
  subspacePerpS V Λ s (S.erase i) ⊔ subspacePerpS V Λ s (insert i S)

theorem subspacePMPerp_eq [Fintype Λ]
    (S : Finset (Fin s)) (i : Fin s) :
    subspacePMPerp V Λ s S i =
      subspacePerpS V Λ s (S.erase i) ⊔ subspacePerpS V Λ s (insert i S) := by
  rfl

/-- The combined `G`-perpendicular subspace `V_{S ± i}^⊥ = V_{S ± i}^⫫ ∩ V^⊥` (Section 4.4). -/
def subspacePMPerpG (V Λ : Type*) (s : ℕ) [Fintype V] [Fintype Λ]
    (S : Finset (Fin s)) (i : Fin s) : Submodule ℝ (WideSpace V Λ s) :=
  subspacePerpSG V Λ s (S.erase i) ⊔ subspacePerpSG V Λ s (insert i S)

theorem subspacePMPerpG_eq [Fintype V] [Fintype Λ]
    (S : Finset (Fin s)) (i : Fin s) :
    subspacePMPerpG V Λ s S i =
      subspacePerpSG V Λ s (S.erase i) ⊔ subspacePerpSG V Λ s (insert i S) := by
  rfl

/-- The subspace `V_{-{σ, σ'}}^⫫ = ⨁_{S : σ, σ' ∉ S} V_S^⫫` (Equation (15)): functions independent
of coordinates `σ` and `σ'`. -/
def subspaceWithoutPair (V Λ : Type*) (s : ℕ) [Fintype Λ]
    (σ σ' : Fin s) : Submodule ℝ (WideSpace V Λ s) :=
  ⨆ (S : Finset (Fin s)) (_ : σ ∉ S ∧ σ' ∉ S), subspacePerpS V Λ s S

theorem subspaceWithoutPair_eq [Fintype Λ] (σ σ' : Fin s) :
    subspaceWithoutPair V Λ s σ σ' =
      ⨆ (S : Finset (Fin s)) (_ : σ ∉ S ∧ σ' ∉ S), subspacePerpS V Λ s S := by
  rfl

/-- Orthogonal projection `P^‖` onto `V^‖`. -/
noncomputable def projPar (V Λ : Type*) (s : ℕ) [Fintype V] [Fintype Λ] :
    WideSpace V Λ s →L[ℝ] WideSpace V Λ s :=
  (subspacePar V Λ s).starProjection

theorem projPar_eq [Fintype V] [Fintype Λ] :
    projPar V Λ s = (subspacePar V Λ s).starProjection := by
  rfl

/-- Orthogonal projection `P^⊥` onto `V^⊥`. -/
noncomputable def projPerp (V Λ : Type*) (s : ℕ) [Fintype V] [Fintype Λ] :
    WideSpace V Λ s →L[ℝ] WideSpace V Λ s :=
  (subspacePerp V Λ s).starProjection

theorem projPerp_eq [Fintype V] [Fintype Λ] :
    projPerp V Λ s = (subspacePerp V Λ s).starProjection := by
  rfl

/-- Orthogonal projection `P_S^⫫` onto `V_S^⫫`. -/
noncomputable def projPerpS (V Λ : Type*) (s : ℕ) [Fintype V] [Fintype Λ]
    (S : Finset (Fin s)) : WideSpace V Λ s →L[ℝ] WideSpace V Λ s :=
  (subspacePerpS V Λ s S).starProjection

theorem projPerpS_eq [Fintype V] [Fintype Λ] (S : Finset (Fin s)) :
    projPerpS V Λ s S = (subspacePerpS V Λ s S).starProjection := by
  rfl

/-- Orthogonal projection `P_S^⊥` onto `V_S^⊥`. -/
noncomputable def projPerpSG (V Λ : Type*) (s : ℕ) [Fintype V] [Fintype Λ]
    (S : Finset (Fin s)) : WideSpace V Λ s →L[ℝ] WideSpace V Λ s :=
  (subspacePerpSG V Λ s S).starProjection

theorem projPerpSG_eq [Fintype V] [Fintype Λ] (S : Finset (Fin s)) :
    projPerpSG V Λ s S = (subspacePerpSG V Λ s S).starProjection := by
  rfl

/-- Orthogonal projection `P_{-{σ, σ'}}^⫫` onto `V_{-{σ, σ'}}^⫫` (Equation (15)). -/
noncomputable def projWithoutPair (V Λ : Type*) (s : ℕ) [Fintype V] [Fintype Λ]
    (σ σ' : Fin s) : WideSpace V Λ s →L[ℝ] WideSpace V Λ s :=
  (subspaceWithoutPair V Λ s σ σ').starProjection

theorem projWithoutPair_eq [Fintype V] [Fintype Λ] (σ σ' : Fin s) :
    projWithoutPair V Λ s σ σ' = (subspaceWithoutPair V Λ s σ σ').starProjection := by
  rfl

end SpaceAndSubspaces

section Operators

variable {V Λ ι : Type*} {s : ℕ} [Fintype V] [Fintype Λ]

/-- **Definition 3** (`paper.md:557`): the intra-cloud Cayley walk operator `H̃` on `X`, given by
`(H̃ f)_g(x) = 𝔼_{c ∈ C} [f_g(x + c)]`. -/
noncomputable def opH [AddGroup Λ] [Fintype ι] (gen : ι → Fin s → Λ) :
    WideSpace V Λ s →L[ℝ] WideSpace V Λ s :=
  LinearMap.toContinuousLinearMap
    { toFun f := WithLp.toLp 2 fun p ↦ 𝔼 j : ι, f (p.1, p.2 + gen j)
      map_add' f₁ f₂ := by
        ext p
        simp only [PiLp.add_apply, Finset.expect_add_distrib]
      map_smul' c f := by
        ext p
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_expect] }

theorem opH_apply [AddGroup Λ] [Fintype ι] (gen : ι → Fin s → Λ)
    (f : WideSpace V Λ s) (g : V) (x : Fin s → Λ) :
    opH (V := V) gen f (g, x) = 𝔼 j : ι, f (g, x + gen j) := by
  rfl

/-- **Definition 4** (`paper.md:565`): the inter-cloud rotation operator `Ġ_i` on `X`, acting on
the `G`-register and the `i`-th `H`-register via `G.rot`. -/
noncomputable def opG (G : Cslib.RotationMap V Λ) (i : Fin s) :
    WideSpace V Λ s →L[ℝ] WideSpace V Λ s :=
  LinearMap.toContinuousLinearMap
    { toFun f := WithLp.toLp 2 fun p ↦
        let q := G.rot (p.1, p.2 i)
        f (q.1, Function.update p.2 i q.2)
      map_add' f₁ f₂ := by
        ext p
        rfl
      map_smul' c f := by
        ext p
        rfl }

theorem opG_apply (G : Cslib.RotationMap V Λ) (i : Fin s)
    (f : WideSpace V Λ s) (g : V) (x : Fin s → Λ) :
    opG G i f (g, x) = f ((G.rot (g, x i)).1, Function.update x i (G.rot (g, x i)).2) := by
  rfl

/-- **Definition 5** (`paper.md:577`): the cloud-level noise operator `Π` multiplying each
`g`-cloud by `π(g)`. -/
noncomputable def opPi (π : V → ℝ) :
    WideSpace V Λ s →L[ℝ] WideSpace V Λ s :=
  LinearMap.toContinuousLinearMap
    { toFun f := WithLp.toLp 2 fun p ↦ π p.1 * f p
      map_add' f₁ f₂ := by
        ext p
        simp only [PiLp.add_apply, mul_add]
      map_smul' c f := by
        ext p
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

theorem opPi_apply (π : V → ℝ) (f : WideSpace V Λ s) (g : V) (x : Fin s → Λ) :
    opPi (Λ := Λ) (s := s) π f (g, x) = π g * f (g, x) := by
  rfl

/-- Equation (12) (`paper.md:588`): the bias `ε = |𝔼_{g ∈ V(G)} [π(g)]|` of `π : V → ℝ`. -/
noncomputable def biasOf (π : V → ℝ) : ℝ :=
  |𝔼 g : V, π g|

theorem biasOf_eq (π : V → ℝ) : biasOf π = |𝔼 g : V, π g| := by
  rfl

theorem biasOf_nonneg (π : V → ℝ) : 0 ≤ biasOf π :=
  abs_nonneg _

/-- Single-letter operator `σ̂ = Π Ġ_σ H̃` (Section 4.5, `paper.md:687`). -/
noncomputable def letterOp [AddGroup Λ] [Fintype ι]
    (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ) (π : V → ℝ) (σ : Fin s) :
    WideSpace V Λ s →L[ℝ] WideSpace V Λ s :=
  (opPi π).comp ((opG G σ).comp (opH gen))

theorem letterOp_eq [AddGroup Λ] [Fintype ι]
    (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ) (π : V → ℝ) (σ : Fin s) :
    letterOp G gen π σ = (opPi π).comp ((opG G σ).comp (opH gen)) := by
  rfl

/-- Word operator `Ŵ = σ̂_{|W|} ⋯ σ̂_1` (Section 4.5, `paper.md:693`), where a word
`w = [σ_{|W|}, …, σ_1]` is applied right-to-left: `wordOp [a, b] = letterOp a ∘ letterOp b`. -/
noncomputable def wordOp [AddGroup Λ] [Fintype ι]
    (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ) (π : V → ℝ) :
    List (Fin s) → (WideSpace V Λ s →L[ℝ] WideSpace V Λ s)
  | [] => ContinuousLinearMap.id ℝ (WideSpace V Λ s)
  | σ :: w => (letterOp G gen π σ).comp (wordOp G gen π w)

@[simp]
theorem wordOp_nil [AddGroup Λ] [Fintype ι]
    (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ) (π : V → ℝ) :
    wordOp G gen π [] = ContinuousLinearMap.id ℝ (WideSpace V Λ s) := by
  rfl

@[simp]
theorem wordOp_cons [AddGroup Λ] [Fintype ι]
    (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ) (π : V → ℝ)
    (σ : Fin s) (w : List (Fin s)) :
    wordOp G gen π (σ :: w) = (letterOp G gen π σ).comp (wordOp G gen π w) := by
  rfl

theorem wordOp_append [AddGroup Λ] [Fintype ι]
    (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ) (π : V → ℝ)
    (w₁ w₂ : List (Fin s)) :
    wordOp G gen π (w₁ ++ w₂) = (wordOp G gen π w₁).comp (wordOp G gen π w₂) := by
  induction w₁ with
  | nil => simp
  | cons σ u ih =>
    simp only [List.cons_append, wordOp_cons, ih, ContinuousLinearMap.comp_assoc]

end Operators

section AllOnes

/-- The normalized all-ones vector `𝟏 ∈ X` with `‖𝟏‖ = 1` (for nonempty `V` and `Λ`). -/
noncomputable def unitAllOnes (V Λ : Type*) (s : ℕ) [Fintype V] [Fintype Λ] :
    WideSpace V Λ s :=
  WithLp.toLp 2 fun _ ↦ (Real.sqrt (Fintype.card (V × (Fin s → Λ)) : ℝ))⁻¹

theorem unitAllOnes_apply {V Λ : Type*} {s : ℕ} [Fintype V] [Fintype Λ]
    (p : V × (Fin s → Λ)) :
    unitAllOnes V Λ s p = (Real.sqrt (Fintype.card (V × (Fin s → Λ)) : ℝ))⁻¹ := by
  rfl

theorem norm_unitAllOnes {V Λ : Type*} {s : ℕ} [Fintype V] [Fintype Λ]
    [Nonempty V] [Nonempty Λ] :
    ‖unitAllOnes V Λ s‖ = 1 := by
  have hpos : (0 : ℝ) < Fintype.card (V × (Fin s → Λ)) := Nat.cast_pos.mpr Fintype.card_pos
  rw [EuclideanSpace.norm_eq]
  simp only [unitAllOnes_apply, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt hpos.le, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ hpos.ne', Real.sqrt_one]

end AllOnes

end Papers.lipics_ccc_2026_21
