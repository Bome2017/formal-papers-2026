module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofía Garzón Mora, Christian Haase,
   "Containments of Tensor Network Varieties", arXiv:2601.19805v1,
   https://arxiv.org/abs/2601.19805. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.PiTensorProduct.Braid
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Papers.arxiv_2601_19805.BinaryAddresses

/-!
# Tensor Networks and Varieties of Tensor Network States

This module formalizes Sections 2.2–2.3 of Sofía Garzón Mora and Christian Haase, *Containments of
Tensor Network Varieties* (`arXiv:2601.19805v1`):

* `TensorNetwork`, `unitNetwork`, `scaleNetwork`, and the variety of tensor network states `tns`
  inside `⨂[𝕜] ℓ : L, V ℓ`, together with dimension monotonicity and the unit hierarchical and
  train-track networks `hierarchicalNetwork` and `trainTrackNetwork`.

## Main declarations

* `Papers.arxiv_2601_19805.rootSpaceEquiv`, `Papers.arxiv_2601_19805.childSplitEquiv`:
  canonical root and binary child tensor-product splittings.
* `Papers.arxiv_2601_19805.TensorNetwork`, `Papers.arxiv_2601_19805.unitNetwork`,
  `Papers.arxiv_2601_19805.scaleNetwork`, `Papers.arxiv_2601_19805.tns`: tensor networks and
  varieties of tensor network states `TNS(𝒯̄)`.
* `Papers.arxiv_2601_19805.hierarchicalNetwork`, `Papers.arxiv_2601_19805.trainTrackNetwork`:
  unit hierarchical (`H𝒯̄_k`) and train-track (`T𝒯̄_n`) tensor networks.

## Source correspondence

* Section 2.2 (`main.tex` lines 336–395): `TensorNetwork`, `unitNetwork`, `scaleNetwork`, `tns`.
* Section 2.3 (`main.tex` lines 396–428): `tns_mono`, `hierarchicalNetwork`, `trainTrackNetwork`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide notes.
-/

public section

namespace Papers.arxiv_2601_19805

open scoped TensorProduct

universe u v w


/-- Canonical isomorphism `V_𝕣 = (⨂_{ℓ ∈ ↓𝕣} V_ℓ) ≃ₗ[𝕜] (⨂_{ℓ : L} V_ℓ)`. -/
noncomputable def rootSpaceEquiv (𝕜 : Type v) [Field 𝕜] {L : Type u}
    (T : FullBinaryTree L) (V : L → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)] :
    (⨂[𝕜] ℓ : T.descendantLeaves T.root, V ℓ.1) ≃ₗ[𝕜] ⨂[𝕜] ℓ : L, V ℓ :=
  PiTensorProduct.braidCongr 𝕜 (fun ℓ : T.descendantLeaves T.root ↦ V ℓ.1) V
    { toFun := fun ℓ ↦ ⟨ℓ, by simp⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    (fun _ ↦ LinearEquiv.refl 𝕜 _)

@[simp]
theorem rootSpaceEquiv_tprod (𝕜 : Type v) [Field 𝕜] {L : Type u}
    (T : FullBinaryTree L) (V : L → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]
    (x : ∀ ℓ : T.descendantLeaves T.root, V ℓ.1) :
    rootSpaceEquiv 𝕜 T V (⨂ₜ[𝕜] ℓ, x ℓ) = ⨂ₜ[𝕜] ℓ, x ⟨ℓ, by simp⟩ := by
  simp [rootSpaceEquiv]

/-- A descendant leaf of `v` not lying under child `c₁` lies under the other child `c₂`. -/
theorem mem_child_right_of_not_left {L : Type u} {T : FullBinaryTree L}
    {v c₁ c₂ : T.Vertex} (hc₁ : c₁ ∈ T.children v) (hc₂ : c₂ ∈ T.children v) (hne : c₁ ≠ c₂)
    {ℓ : L} (hℓv : ℓ ∈ T.descendantLeaves v) (hn₁ : ℓ ∉ T.descendantLeaves c₁) :
    ℓ ∈ T.descendantLeaves c₂ := by
  have hunion := (T.descendantLeaves_eq_union_children hc₁ hc₂ hne).1
  rw [hunion] at hℓv
  rcases hℓv with h1 | h2
  · exact False.elim (hn₁ h1)
  · exact h2

/-- Canonical splitting isomorphism `(⨂_{ℓ ∈ ↓c₁} V_ℓ) ⊗ (⨂_{ℓ ∈ ↓c₂} V_ℓ) ≃ₗ[𝕜] (⨂_{ℓ ∈ ↓v} V_ℓ)`
for distinct children `c₁, c₂ ∈ T.children v`. -/
noncomputable def childSplitEquiv (𝕜 : Type v) [Field 𝕜] {L : Type u}
    (T : FullBinaryTree L) (V : L → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]
    {v c₁ c₂ : T.Vertex} (hc₁ : c₁ ∈ T.children v) (hc₂ : c₂ ∈ T.children v) (hne : c₁ ≠ c₂) :
    (⨂[𝕜] ℓ : T.descendantLeaves c₁, V ℓ.1) ⊗[𝕜] (⨂[𝕜] ℓ : T.descendantLeaves c₂, V ℓ.1) ≃ₗ[𝕜]
      ⨂[𝕜] ℓ : T.descendantLeaves v, V ℓ.1 := by
  classical
  let S₁ : Set (T.descendantLeaves v) := {x | x.1 ∈ T.descendantLeaves c₁}
  have hunion := T.descendantLeaves_eq_union_children hc₁ hc₂ hne
  let eLeft : T.descendantLeaves c₁ ≃ S₁ :=
    { toFun := fun x ↦ ⟨⟨x.1, hunion.1 ▸ Or.inl x.2⟩, x.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eRight : T.descendantLeaves c₂ ≃ (S₁ᶜ : Set (T.descendantLeaves v)) :=
    { toFun := fun x ↦
        ⟨⟨x.1, hunion.1 ▸ Or.inr x.2⟩,
          fun hx1 ↦ Set.disjoint_left.mp hunion.2 hx1 x.2⟩
      invFun := fun x ↦ ⟨x.1.1, mem_child_right_of_not_left hc₁ hc₂ hne x.1.2 x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (TensorProduct.congr
      (PiTensorProduct.braidCongr 𝕜 (fun x : T.descendantLeaves c₁ ↦ V x.1)
        (fun y : S₁ ↦ V y.1.1) eLeft.symm (fun _ ↦ LinearEquiv.refl 𝕜 _))
      (PiTensorProduct.braidCongr 𝕜 (fun x : T.descendantLeaves c₂ ↦ V x.1)
        (fun y : (S₁ᶜ : Set (T.descendantLeaves v)) ↦ V y.1.1) eRight.symm
        (fun _ ↦ LinearEquiv.refl 𝕜 _))).trans
    (PiTensorProduct.subsetInsertEquiv 𝕜 (fun x : T.descendantLeaves v ↦ V x.1) S₁)

theorem childSplitEquiv_tmul_tprod (𝕜 : Type v) [Field 𝕜] {L : Type u}
    (T : FullBinaryTree L) (V : L → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]
    {v c₁ c₂ : T.Vertex} (hc₁ : c₁ ∈ T.children v) (hc₂ : c₂ ∈ T.children v) (hne : c₁ ≠ c₂)
    (x : ∀ ℓ : T.descendantLeaves c₁, V ℓ.1) (y : ∀ ℓ : T.descendantLeaves c₂, V ℓ.1) :
    childSplitEquiv 𝕜 T V hc₁ hc₂ hne ((⨂ₜ[𝕜] ℓ, x ℓ) ⊗ₜ[𝕜] (⨂ₜ[𝕜] ℓ, y ℓ)) =
      ⨂ₜ[𝕜] ℓ : T.descendantLeaves v,
        @dite (V ℓ.1) (ℓ.1 ∈ T.descendantLeaves c₁) (Classical.propDecidable _)
          (fun h1 ↦ x ⟨ℓ.1, h1⟩)
          (fun h1 ↦ y ⟨ℓ.1, mem_child_right_of_not_left hc₁ hc₂ hne ℓ.2 h1⟩) := by
  classical
  simp only [childSplitEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    PiTensorProduct.braidCongr_tprod, LinearEquiv.refl_apply,
    PiTensorProduct.subsetInsertEquiv_tmul_tprod]
  congr 1

/-- A tensor network `𝒯̄ = (𝒯, 𝕍, f)` over `𝕜` consists of a full binary tree `T` on `L`, leaf
spaces `V : L → Type*`, and a dimension vector `dimensionVec : T.Vertex → ℕ` (`main.tex` lines
351–359). -/
structure TensorNetwork (𝕜 : Type v) [Field 𝕜] {L : Type u}
    (T : FullBinaryTree L) (V : L → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)] where
  /-- Vertex dimension vector `f ∈ ℕ^𝒱`. -/
  dimensionVec : T.Vertex → ℕ

/-- The unit tensor network `(𝒯, 𝕍, 𝟙)` with `f_v = 1` for all `v ∈ 𝒱` (`main.tex` line 356). -/
def unitNetwork (𝕜 : Type v) [Field 𝕜] {L : Type u}
    (T : FullBinaryTree L) (V : L → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)] :
    TensorNetwork 𝕜 T V :=
  ⟨fun _ ↦ 1⟩

@[simp]
theorem unitNetwork_dimensionVec (𝕜 : Type v) [Field 𝕜] {L : Type u}
    (T : FullBinaryTree L) (V : L → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]
    (v : T.Vertex) : (unitNetwork 𝕜 T V).dimensionVec v = 1 := by rfl

/-- Scaled tensor network `r 𝒯̄ = (𝒯, 𝕍, r f)` (`main.tex` lines 357–359). -/
def scaleNetwork {𝕜 : Type v} [Field 𝕜] {L : Type u} {T : FullBinaryTree L}
    {V : L → Type w} [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]
    (r : ℕ) (N : TensorNetwork 𝕜 T V) : TensorNetwork 𝕜 T V :=
  ⟨fun v ↦ r * N.dimensionVec v⟩

@[simp]
theorem scaleNetwork_dimensionVec {𝕜 : Type v} [Field 𝕜] {L : Type u} {T : FullBinaryTree L}
    {V : L → Type w} [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]
    (r : ℕ) (N : TensorNetwork 𝕜 T V) (v : T.Vertex) :
    (scaleNetwork r N).dimensionVec v = r * N.dimensionVec v := by rfl

/-- The variety (set) of tensor network states `TNS(𝒯̄) ⊆ ⨂_{ℓ : L} V_ℓ` (`main.tex` lines
361–369): tensors `t` witnessed by subspaces `U_v ≤ V_v = ⨂_{ℓ ∈ ↓v} V_ℓ` of `𝕜`-dimension at most
`f_v` with `t ∈ U_𝕣` and `U_v ⊆ U_{c₁} ⊗ U_{c₂}` at every internal node. -/
def tns {𝕜 : Type v} [Field 𝕜] {L : Type u} {T : FullBinaryTree L}
    {V : L → Type w} [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]
    (N : TensorNetwork 𝕜 T V) : Set (⨂[𝕜] ℓ : L, V ℓ) :=
  {t | ∃ U : ∀ v : T.Vertex, Submodule 𝕜 (⨂[𝕜] ℓ : T.descendantLeaves v, V ℓ.1),
    (∀ v : T.Vertex, Module.rank 𝕜 (U v) ≤ (N.dimensionVec v : Cardinal)) ∧
    (rootSpaceEquiv 𝕜 T V).symm t ∈ U T.root ∧
    ∀ (v c₁ c₂ : T.Vertex) (hc₁ : c₁ ∈ T.children v) (hc₂ : c₂ ∈ T.children v) (hne : c₁ ≠ c₂),
      U v ≤ (LinearMap.range (TensorProduct.mapIncl (U c₁) (U c₂))).map
        (childSplitEquiv 𝕜 T V hc₁ hc₂ hne).toLinearMap}

theorem mem_tns_iff {𝕜 : Type v} [Field 𝕜] {L : Type u} {T : FullBinaryTree L}
    {V : L → Type w} [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]
    (N : TensorNetwork 𝕜 T V) (t : ⨂[𝕜] ℓ : L, V ℓ) :
    t ∈ tns N ↔
      ∃ U : ∀ v : T.Vertex, Submodule 𝕜 (⨂[𝕜] ℓ : T.descendantLeaves v, V ℓ.1),
        (∀ v : T.Vertex, Module.rank 𝕜 (U v) ≤ (N.dimensionVec v : Cardinal)) ∧
        (rootSpaceEquiv 𝕜 T V).symm t ∈ U T.root ∧
        ∀ (v c₁ c₂ : T.Vertex) (hc₁ : c₁ ∈ T.children v) (hc₂ : c₂ ∈ T.children v)
          (hne : c₁ ≠ c₂),
          U v ≤ (LinearMap.range (TensorProduct.mapIncl (U c₁) (U c₂))).map
            (childSplitEquiv 𝕜 T V hc₁ hc₂ hne).toLinearMap := Iff.rfl

/-- Zero belongs to every tensor network state variety `TNS(𝒯̄)`. -/
theorem zero_mem_tns {𝕜 : Type v} [Field 𝕜] {L : Type u} {T : FullBinaryTree L}
    {V : L → Type w} [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]
    (N : TensorNetwork 𝕜 T V) : (0 : ⨂[𝕜] ℓ : L, V ℓ) ∈ tns N :=
  ⟨fun _ ↦ ⊥, fun _ ↦ by simp, by simp, fun _ _ _ _ _ _ ↦ by simp⟩

/-- Componentwise monotonicity: `f ≤ f'` implies `TNS(𝒯, 𝕍, f) ⊆ TNS(𝒯, 𝕍, f')`
(`main.tex` lines 414–416). -/
theorem tns_mono {𝕜 : Type v} [Field 𝕜] {L : Type u} {T : FullBinaryTree L}
    {V : L → Type w} [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]
    {N N' : TensorNetwork 𝕜 T V} (hle : ∀ v : T.Vertex, N.dimensionVec v ≤ N'.dimensionVec v) :
    tns N ⊆ tns N' := by
  rintro t ⟨U, hrank, hroot, hnest⟩
  exact ⟨U, fun v ↦ le_trans (hrank v) (Nat.cast_le.mpr (hle v)), hroot, hnest⟩

/-- Unit hierarchical network `H𝒯̄_k = (H𝒯_k, 𝕍, 𝟙)` (`main.tex` line 425). -/
noncomputable def hierarchicalNetwork (𝕜 : Type v) [Field 𝕜] (k : ℕ)
    (V : Fin (2 ^ k) → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)] :
    TensorNetwork 𝕜 (hierarchicalTree k) V :=
  unitNetwork 𝕜 (hierarchicalTree k) V

theorem hierarchicalNetwork_def (𝕜 : Type v) [Field 𝕜] (k : ℕ)
    (V : Fin (2 ^ k) → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)] :
    hierarchicalNetwork 𝕜 k V = unitNetwork 𝕜 (hierarchicalTree k) V := by rfl

@[simp]
theorem hierarchicalNetwork_dimensionVec (𝕜 : Type v) [Field 𝕜] (k : ℕ)
    (V : Fin (2 ^ k) → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]
    (v : (hierarchicalTree k).Vertex) :
    (hierarchicalNetwork 𝕜 k V).dimensionVec v = 1 := by rfl

/-- Unit train-track network `T𝒯̄_n = (T𝒯_n, 𝕍, 𝟙)` (`main.tex` line 426). -/
noncomputable def trainTrackNetwork (𝕜 : Type v) [Field 𝕜] (n : ℕ) (hn : 0 < n)
    (V : Fin n → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)] :
    TensorNetwork 𝕜 (trainTrackTree n hn) V :=
  unitNetwork 𝕜 (trainTrackTree n hn) V

theorem trainTrackNetwork_def (𝕜 : Type v) [Field 𝕜] (n : ℕ) (hn : 0 < n)
    (V : Fin n → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)] :
    trainTrackNetwork 𝕜 n hn V = unitNetwork 𝕜 (trainTrackTree n hn) V := by rfl

@[simp]
theorem trainTrackNetwork_dimensionVec (𝕜 : Type v) [Field 𝕜] (n : ℕ) (hn : 0 < n)
    (V : Fin n → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]
    (v : (trainTrackTree n hn).Vertex) :
    (trainTrackNetwork 𝕜 n hn V).dimensionVec v = 1 := by rfl

end Papers.arxiv_2601_19805
