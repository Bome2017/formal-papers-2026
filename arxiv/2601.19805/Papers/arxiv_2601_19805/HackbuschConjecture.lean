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

public import Papers.arxiv_2601_19805.Contraction
public import Papers.arxiv_2601_19805.PlaneTrees

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Matching Tensors, Proposition 2.6, and the Hackbusch Conjecture

This module constructs matching tensors over arbitrary fields `𝕜` and leaf vector spaces `V ℓ` of
`𝕜`-rank at least `r`, proves `flatteningRank = r ^ crossingCount`, and deduces Proposition 2.6 and
Theorem 2.5 (the Hackbusch Conjecture) of Sofía Garzón Mora and Christian Haase, *Containments of
Tensor Network Varieties* (`arXiv:2601.19805v1`).

## Main declarations

* `Papers.arxiv_2601_19805.LeafMatching`, `Papers.arxiv_2601_19805.LeafMatching.crossingCount`,
  `Papers.arxiv_2601_19805.matchingTensor`,
  `Papers.arxiv_2601_19805.flatteningRank_matchingTensor`
* `Papers.arxiv_2601_19805.exists_mem_tns_notMem_tns_of_leafMatching`
* `Papers.arxiv_2601_19805.exists_trainTrack_matching_cut_two`,
  `Papers.arxiv_2601_19805.not_tns_trainTrack_subset_hierarchical_pred`,
  `Papers.arxiv_2601_19805.not_tns_trainTrack_subset_hierarchical_pred_id`
* `Papers.arxiv_2601_19805.exists_hierarchical_matching_cut`,
  `Papers.arxiv_2601_19805.hackbusch_conjecture_not_subset`,
  `Papers.arxiv_2601_19805.hackbusch_conjecture_not_subset_id`

## Source correspondence & errata

* Theorem 2.5 (`main.tex` lines 453–461, Buczyńska–Buczyński–Michałek Theorem 4.3) and
  Proposition 2.6 (`main.tex` lines 463–468, Buczyńska–Buczyński–Michałek Proposition 4.6).
* Source discrepancies: None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_19805

open scoped TensorProduct

universe u u' v w w'

/-! ### 1. Leaf Matchings and Crossing Counts -/

/-- A finite collection of pairwise disjoint ordered pairs of leaves in `L`. -/
structure LeafMatching (L : Type u) where
  /-- Number of matched leaf pairs. -/
  numPairs : ℕ
  /-- Injection of `numPairs` pairs of endpoints `(i, false)` and `(i, true)` into `L`. -/
  endpoints : Fin numPairs × Bool ↪ L

namespace LeafMatching

variable {L : Type u} {L' : Type u'}

/-- Left endpoint `(i, false)` of the `i`-th matched pair in `M`. -/
@[expose] def left (M : LeafMatching L) (i : Fin M.numPairs) : L := M.endpoints (i, false)

/-- Right endpoint `(i, true)` of the `i`-th matched pair in `M`. -/
@[expose] def right (M : LeafMatching L) (i : Fin M.numPairs) : L := M.endpoints (i, true)

@[simp] theorem left_inj (M : LeafMatching L) {i j : Fin M.numPairs} :
    M.left i = M.left j ↔ i = j :=
  ⟨fun h ↦ (Prod.mk.inj (M.endpoints.injective h)).1, fun h ↦ h ▸ rfl⟩

@[simp] theorem right_inj (M : LeafMatching L) {i j : Fin M.numPairs} :
    M.right i = M.right j ↔ i = j :=
  ⟨fun h ↦ (Prod.mk.inj (M.endpoints.injective h)).1, fun h ↦ h ▸ rfl⟩

@[simp] theorem left_ne_right (M : LeafMatching L) (i j : Fin M.numPairs) : M.left i ≠ M.right j :=
  fun h ↦ Bool.false_ne_true (Prod.mk.inj (M.endpoints.injective h)).2

@[simp] theorem right_ne_left (M : LeafMatching L) (i j : Fin M.numPairs) : M.right i ≠ M.left j :=
  fun h ↦ M.left_ne_right j i h.symm

/-- Pushforward of a leaf matching along an embedding `f : L ↪ L'`. -/
@[expose] def map (M : LeafMatching L) (f : L ↪ L') : LeafMatching L' :=
  ⟨M.numPairs, M.endpoints.trans f⟩

/-- Number of matched pairs in `M` having one endpoint inside `S` and one outside `S`. -/
noncomputable def crossingCount (M : LeafMatching L) (S : Set L) : ℕ :=
  let _ : DecidablePred (· ∈ S) := Classical.decPred (· ∈ S)
  (Finset.univ.filter fun i : Fin M.numPairs ↦ (M.left i ∈ S ↔ M.right i ∉ S)).card

theorem crossingCount_def (M : LeafMatching L) (S : Set L) [DecidablePred (· ∈ S)] :
    M.crossingCount S =
      (Finset.univ.filter fun i : Fin M.numPairs ↦ (M.left i ∈ S ↔ M.right i ∉ S)).card := by
  have hdec : Classical.decPred (· ∈ S) = ‹DecidablePred (· ∈ S)› := Subsingleton.elim _ _
  unfold crossingCount; rw [hdec]

theorem crossingCount_le_numPairs (M : LeafMatching L) (S : Set L) :
    M.crossingCount S ≤ M.numPairs := by
  classical rw [crossingCount_def]; exact (Finset.card_filter_le _ _).trans (by simp)

@[simp] theorem crossingCount_univ (M : LeafMatching L) : M.crossingCount Set.univ = 0 := by
  classical rw [crossingCount_def]; simp

@[simp] theorem crossingCount_empty (M : LeafMatching L) : M.crossingCount ∅ = 0 := by
  classical rw [crossingCount_def]; simp

/-- Complement symmetry: `M.crossingCount Sᶜ = M.crossingCount S`. -/
@[simp] theorem crossingCount_compl (M : LeafMatching L) (S : Set L) :
    M.crossingCount Sᶜ = M.crossingCount S := by
  classical
  rw [crossingCount_def, crossingCount_def]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff]; tauto

/-- A singleton subset `{ℓ}` cuts at most one pair of `M` by endpoint injectivity. -/
theorem crossingCount_singleton_le_one (M : LeafMatching L) (ℓ : L) :
    M.crossingCount {ℓ} ≤ 1 := by
  classical
  rw [crossingCount_def, Finset.card_le_one_iff]; intro i j hi hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff] at hi hj
  have hex (k : Fin M.numPairs) (hk : M.left k = ℓ ↔ M.right k ≠ ℓ) : ∃ b, M.endpoints (k, b) = ℓ :=
    if h : M.left k = ℓ then ⟨false, h⟩ else ⟨true, Classical.not_not.mp (mt hk.mpr h)⟩
  obtain ⟨b₁, hb₁⟩ := hex i hi; obtain ⟨b₂, hb₂⟩ := hex j hj
  exact (Prod.mk.inj (M.endpoints.injective (hb₁.trans hb₂.symm))).1

/-- Pushforward compatibility of `crossingCount` along an embedding `f : L ↪ L'`. -/
@[simp] theorem crossingCount_map (M : LeafMatching L) (f : L ↪ L') (S' : Set L') :
    (M.map f).crossingCount S' = M.crossingCount (f ⁻¹' S') := by
  classical rw [crossingCount_def, crossingCount_def]; rfl

/-- Preimage under a leaf equivalence `π : L ≃ L'` intertwines `crossingCount` with `M.map`. -/
theorem crossingCount_preimage_equiv (M : LeafMatching L) (π : L ≃ L') (S' : Set L') :
    M.crossingCount (π ⁻¹' S') = (M.map π.toEmbedding).crossingCount S' :=
  (M.crossingCount_map π.toEmbedding S').symm

private def insertPair (M : LeafMatching L) (x y : L) (hxy : x ≠ y)
    (hx : ∀ p, M.endpoints p ≠ x) (hy : ∀ p, M.endpoints p ≠ y) : LeafMatching L :=
  ⟨M.numPairs + 1, fun (i, b) ↦ Fin.cases (if b then y else x) (fun j ↦ M.endpoints (j, b)) i, by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h; dsimp only at h
    induction i₁ using Fin.cases <;> induction i₂ using Fin.cases
    · simp only [Fin.cases_zero] at h
      cases b₁ <;> cases b₂ <;> first | rfl | exact False.elim (hxy h) |
        exact False.elim (hxy h.symm)
    · simp only [Fin.cases_zero, Fin.cases_succ] at h
      cases b₁ <;> [exact False.elim (hx (_, b₂) h.symm); exact False.elim (hy (_, b₂) h.symm)]
    · simp only [Fin.cases_zero, Fin.cases_succ] at h
      cases b₂ <;> [exact False.elim (hx (_, b₁) h); exact False.elim (hy (_, b₁) h)]
    · simp only [Fin.cases_succ] at h
      rcases Prod.mk.inj (M.endpoints.injective h) with ⟨rfl, rfl⟩; rfl⟩

private theorem crossingCount_insertPair (M : LeafMatching L) (x y : L) (hxy : x ≠ y)
    (hx : ∀ p, M.endpoints p ≠ x) (hy : ∀ p, M.endpoints p ≠ y) (S : Set L)
    [DecidablePred (· ∈ S)] :
    (M.insertPair x y hxy hx hy).crossingCount S =
      M.crossingCount S + (if (x ∈ S ↔ y ∉ S) then 1 else 0) := by
  let M' := M.insertPair x y hxy hx hy
  have h0L : M'.left (0 : Fin (M.numPairs + 1)) = x := rfl
  have h0R : M'.right (0 : Fin (M.numPairs + 1)) = y := rfl
  have hsL (j : Fin M.numPairs) : M'.left j.succ = M.left j := rfl
  have hsR (j : Fin M.numPairs) : M'.right j.succ = M.right j := rfl
  rw [crossingCount_def, crossingCount_def, Finset.card_filter, Finset.card_filter]
  change (∑ i : Fin (M.numPairs + 1), if M'.left i ∈ S ↔ M'.right i ∉ S then 1 else 0) = _
  rw [Fin.sum_univ_succ, h0L, h0R]; simp_rw [hsL, hsR]; exact Nat.add_comm _ _

end LeafMatching

/-! ### 2. Matching Tensors and Exact Flattening-Rank Formula -/

section MatchingTensor

variable {𝕜 : Type v} [Field 𝕜] {L : Type u}
  {V : L → Type w} [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]

private noncomputable def slotBasisIndexEmb (r : ℕ)
    (hdim : ∀ ℓ : L, (r : Cardinal) ≤ Module.rank 𝕜 (V ℓ)) (ℓ : L) :
    Fin r ↪ Module.Basis.ofVectorSpaceIndex 𝕜 (V ℓ) :=
  have hcard : Cardinal.mk (ULift.{w} (Fin r)) ≤
      Cardinal.mk (Module.Basis.ofVectorSpaceIndex 𝕜 (V ℓ)) := by
    rw [(Module.Basis.ofVectorSpace 𝕜 (V ℓ)).mk_eq_rank'']; simpa using hdim ℓ
  Equiv.ulift.symm.toEmbedding.trans (Classical.choice ((Cardinal.le_def _ _).mp hcard))
private noncomputable def slotBasisVec (r : ℕ)
    (hdim : ∀ ℓ : L, (r : Cardinal) ≤ Module.rank 𝕜 (V ℓ)) (ℓ : L) (j : Fin r) : V ℓ :=
  Module.Basis.ofVectorSpace 𝕜 (V ℓ) (slotBasisIndexEmb r hdim ℓ j)
private noncomputable def slotBasisCoord (r : ℕ)
    (hdim : ∀ ℓ : L, (r : Cardinal) ≤ Module.rank 𝕜 (V ℓ)) (ℓ : L) (j : Fin r) :
    Module.Dual 𝕜 (V ℓ) :=
  (Module.Basis.ofVectorSpace 𝕜 (V ℓ)).coord (slotBasisIndexEmb r hdim ℓ j)
private theorem slotBasisCoord_slotBasisVec (r : ℕ)
    (hdim : ∀ ℓ : L, (r : Cardinal) ≤ Module.rank 𝕜 (V ℓ)) (ℓ : L) (i j : Fin r) :
    slotBasisCoord r hdim ℓ i (slotBasisVec r hdim ℓ j) = if i = j then 1 else 0 := by
  classical
  simp only [slotBasisCoord, slotBasisVec, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, (slotBasisIndexEmb r hdim ℓ).injective.eq_iff, eq_comm]

private noncomputable def matchingSlot (M : LeafMatching L) (r : ℕ) (hr : 1 ≤ r)
    (hdim : ∀ ℓ : L, (r : Cardinal) ≤ Module.rank 𝕜 (V ℓ)) (α : Fin M.numPairs → Fin r) (ℓ : L) :
    V ℓ :=
  let _ := Classical.propDecidable (∃ p : Fin M.numPairs × Bool, M.endpoints p = ℓ)
  if h : ∃ p : Fin M.numPairs × Bool, M.endpoints p = ℓ then
    slotBasisVec r hdim ℓ (α (Classical.choose h).1)
  else slotBasisVec r hdim ℓ ⟨0, hr⟩
private theorem matchingSlot_congr (M : LeafMatching L) (r : ℕ) (hr : 1 ≤ r)
    (hdim : ∀ ℓ : L, (r : Cardinal) ≤ Module.rank 𝕜 (V ℓ)) {α₁ α₂ : Fin M.numPairs → Fin r} {ℓ : L}
    (h : ∀ i : Fin M.numPairs, (M.left i = ℓ ∨ M.right i = ℓ) → α₁ i = α₂ i) :
    matchingSlot M r hr hdim α₁ ℓ = matchingSlot M r hr hdim α₂ ℓ := by
  unfold matchingSlot; dsimp only
  by_cases hex : ∃ p : Fin M.numPairs × Bool, M.endpoints p = ℓ
  · simp only [hex, ↓reduceDIte]; let p := Classical.choose hex
    have hp : M.endpoints p = ℓ := Classical.choose_spec hex
    exact congrArg _ (h p.1 (by rcases p with ⟨_, _ | _⟩ <;> [exact Or.inl hp; exact Or.inr hp]))
  · simp only [hex, ↓reduceDIte]

private noncomputable def matchingSubsetDual (M : LeafMatching L) (r : ℕ) (hr : 1 ≤ r)
    (hdim : ∀ ℓ : L, (r : Cardinal) ≤ Module.rank 𝕜 (V ℓ)) (U : Set L) [Fintype U]
    (ξ : Fin M.numPairs → Fin r) : Module.Dual 𝕜 (⨂[𝕜] ℓ : U, V ℓ.1) :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra 𝕜 U 𝕜).compLinearMap fun ℓ : U ↦
    let _ := Classical.propDecidable (∃ p : Fin M.numPairs × Bool, M.endpoints p = ℓ.1)
    if h : ∃ p : Fin M.numPairs × Bool, M.endpoints p = ℓ.1 then
      slotBasisCoord r hdim ℓ.1 (ξ (Classical.choose h).1)
    else slotBasisCoord r hdim ℓ.1 ⟨0, hr⟩)
private theorem matchingSubsetDual_tprod (M : LeafMatching L) (r : ℕ) (hr : 1 ≤ r)
    (hdim : ∀ ℓ : L, (r : Cardinal) ≤ Module.rank 𝕜 (V ℓ)) (U : Set L) [Fintype U]
    [DecidablePred (· ∈ U)] (ξ α : Fin M.numPairs → Fin r) :
    matchingSubsetDual M r hr hdim U ξ (⨂ₜ[𝕜] ℓ : U, matchingSlot M r hr hdim α ℓ.1) =
      if (∀ i : Fin M.numPairs, (M.left i ∈ U ∨ M.right i ∈ U) → ξ i = α i) then 1 else 0 := by
  classical
  simp only [matchingSubsetDual, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  split_ifs with hall
  · refine Finset.prod_eq_one fun ⟨ℓ, hℓ⟩ _ ↦ ?_
    unfold matchingSlot; dsimp only
    by_cases hex : ∃ p : Fin M.numPairs × Bool, M.endpoints p = ℓ
    · simp only [hex, ↓reduceDIte, slotBasisCoord_slotBasisVec]; let p := Classical.choose hex
      have hp : M.endpoints p = ℓ := Classical.choose_spec hex
      have hor : M.left p.1 ∈ U ∨ M.right p.1 ∈ U := by
        rw [← hp] at hℓ; rcases p with ⟨_, _ | _⟩ <;> [exact Or.inl hℓ; exact Or.inr hℓ]
      simp [show ξ (Classical.choose hex).1 = α (Classical.choose hex).1 from hall p.1 hor]
    · simp [hex, slotBasisCoord_slotBasisVec]
  · push Not at hall; obtain ⟨i, hor, hne⟩ := hall
    obtain ⟨b, hbU⟩ : ∃ b, M.endpoints (i, b) ∈ U :=
      hor.elim (fun hL ↦ ⟨false, hL⟩) (fun hR ↦ ⟨true, hR⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨M.endpoints (i, b), hbU⟩) ?_
    unfold matchingSlot; dsimp only
    have hex : ∃ p, M.endpoints p = M.endpoints (i, b) := ⟨(i, b), rfl⟩
    simp only [hex, ↓reduceDIte, slotBasisCoord_slotBasisVec]
    rw [congrArg Prod.fst (M.endpoints.injective (Classical.choose_spec hex))]; simp [hne]

variable (𝕜 V) in
/-- The matching tensor `∑_{α : Fin M.numPairs → Fin r} ⨂_ℓ v_{ℓ, α}` associated to a leaf
matching `M` and bond parameter `r ≥ 1` (`main.tex` lines 450–468). -/
noncomputable def matchingTensor (M : LeafMatching L) (r : ℕ) (hr : 1 ≤ r)
    (hdim : ∀ ℓ : L, (r : Cardinal) ≤ Module.rank 𝕜 (V ℓ)) : ⨂[𝕜] ℓ : L, V ℓ :=
  ∑ α : Fin M.numPairs → Fin r, ⨂ₜ[𝕜] ℓ, matchingSlot M r hr hdim α ℓ

/-- Exact flattening-rank formula for matching tensors: for every leaf subset `S ⊆ L` on a finite
leaf set `L`, `flatteningRank 𝕜 V S (matchingTensor 𝕜 V M r hr hdim) = r ^ M.crossingCount S`. -/
theorem flatteningRank_matchingTensor [Finite L] (M : LeafMatching L) (r : ℕ) (hr : 1 ≤ r)
    (hdim : ∀ ℓ : L, (r : Cardinal) ≤ Module.rank 𝕜 (V ℓ)) (S : Set L) :
    flatteningRank 𝕜 V S (matchingTensor 𝕜 V M r hr hdim) = r ^ M.crossingCount S := by
  classical
  cases nonempty_fintype L
  let C := Finset.univ.filter fun i : Fin M.numPairs ↦ (M.left i ∈ S ↔ M.right i ∉ S)
  let I (U : Set L) := Finset.univ.filter fun i : Fin M.numPairs ↦ M.left i ∈ U ∧ M.right i ∈ U
  have hC_card : C.card = M.crossingCount S := (M.crossingCount_def S).symm
  have hI₂_of {i : Fin M.numPairs} (hc : i ∉ C) (h1 : i ∉ I S) : i ∈ I Sᶜ := by
    simp only [C, I, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff] at hc h1 ⊢
    tauto
  let αEquiv : ((C → Fin r) × (I S → Fin r) × (I Sᶜ → Fin r)) ≃ (Fin M.numPairs → Fin r) :=
    { toFun := fun ⟨γ, β₁, β₂⟩ i ↦
        if hc : i ∈ C then γ ⟨i, hc⟩
        else if h1 : i ∈ I S then β₁ ⟨i, h1⟩ else β₂ ⟨i, hI₂_of hc h1⟩
      invFun := fun α ↦ (fun i ↦ α i.1, fun i ↦ α i.1, fun i ↦ α i.1)
      left_inv := fun ⟨γ, β₁, β₂⟩ ↦ Prod.ext (funext fun ⟨i, hc⟩ ↦ by simp [hc])
        (Prod.ext (funext fun ⟨i, h1⟩ ↦ by
            have hnc : i ∉ C := by simp [C, I] at h1 ⊢; tauto
            simp [hnc, h1])
          (funext fun ⟨i, h2⟩ ↦ by
            have hnc : i ∉ C := by simp [C, I] at h2 ⊢; tauto
            have hn1 : i ∉ I S := by simp [I] at h2 ⊢; tauto
            simp [hnc, hn1]))
      right_inv := fun α ↦ funext fun i ↦ by dsimp only; split_ifs <;> rfl }
  let j₀ : Fin r := ⟨0, hr⟩
  let partFn (U : Set L) (γ : C → Fin r) (β : I U → Fin r) (i : Fin M.numPairs) : Fin r :=
    if hc : i ∈ C then γ ⟨i, hc⟩ else if h1 : i ∈ I U then β ⟨i, h1⟩ else j₀
  let halfSum (U : Set L) (γ : C → Fin r) : ⨂[𝕜] ℓ : U, V ℓ.1 :=
    ∑ β : I U → Fin r, ⨂ₜ[𝕜] ℓ : U, matchingSlot M r hr hdim (partFn U γ β) ℓ.1
  have hsplit : (PiTensorProduct.subsetInsertEquiv 𝕜 V S).symm (matchingTensor 𝕜 V M r hr hdim) =
      ∑ γ : C → Fin r, halfSum S γ ⊗ₜ[𝕜] halfSum Sᶜ γ := by
    rw [matchingTensor, map_sum, ← Equiv.sum_comp αEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_; rw [Fintype.sum_prod_type, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun β₁ _ ↦ ?_; rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun β₂ _ ↦ ?_
    rw [PiTensorProduct.subsetInsertEquiv_symm_tprod]; congr 2 <;> funext ⟨ℓ, hℓ⟩ <;>
      refine matchingSlot_congr M r hr hdim fun i hor ↦ ?_
    · by_cases hc : i ∈ C
      · simp [partFn, αEquiv, hc]
      · have h1 : i ∈ I S := by
          simp only [C, I, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          rcases hor with rfl | rfl <;> tauto
        simp [partFn, αEquiv, hc, h1]
    · by_cases hc : i ∈ C
      · simp [partFn, αEquiv, hc]
      · have h2 : i ∈ I Sᶜ := by
          have : ℓ ∉ S := hℓ
          simp only [C, I, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff] at hc ⊢
          rcases hor with rfl | rfl <;> tauto
        have hn1 : i ∉ I S := by simp [I] at h2 ⊢; tauto
        simp [partFn, αEquiv, hc, hn1, h2]
  have hcard_idx : Fintype.card (C → Fin r) = r ^ M.crossingCount S := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hC_card]
  rw [flatteningRank_def, subsetContractionSubspace_def]; refine le_antisymm ?_ ?_
  · rw [hsplit, ← hcard_idx]
    have hsub : contractionSubspace 𝕜 _ _ (∑ γ : C → Fin r, halfSum S γ ⊗ₜ[𝕜] halfSum Sᶜ γ) ≤
        Submodule.span 𝕜 (Set.range (halfSum Sᶜ)) := fun y hy ↦ by
      obtain ⟨g, rfl⟩ := (mem_contractionSubspace_iff _ _).mp hy
      rw [contractApply_apply, TensorProduct.tmul_sum, map_sum]
      exact Submodule.sum_mem _ fun γ _ ↦
        tensorContraction_tmul_tmul g (halfSum S γ) (halfSum Sᶜ γ) ▸
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, rfl⟩)
    have hfin : Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range (halfSum Sᶜ))) :=
      FiniteDimensional.span_of_finite 𝕜 (Set.finite_range (halfSum Sᶜ))
    refine le_trans (LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hsub))
      (le_trans (finrank_span_le_card _) ?_)
    rw [Set.toFinset_range]; exact Finset.card_image_le
  · let ξOf (δ : C → Fin r) (i : Fin M.numPairs) : Fin r := if hc : i ∈ C then δ ⟨i, hc⟩ else j₀
    have hdual {U : Set L} [Fintype U]
        (hCU : ∀ i, i ∈ C ↔ (M.left i ∈ U ↔ M.right i ∉ U)) (δ γ : C → Fin r) :
        matchingSubsetDual M r hr hdim U (ξOf δ) (halfSum U γ) = if δ = γ then 1 else 0 := by
      have hiff (β : I U → Fin r) :
          (∀ i, (M.left i ∈ U ∨ M.right i ∈ U) → ξOf δ i = partFn U γ β i) ↔
            δ = γ ∧ β = (fun _ ↦ j₀) :=
        ⟨fun hall ↦ ⟨funext fun ⟨i, hc⟩ ↦ by
              simpa [ξOf, partFn, hc] using hall i (by have := (hCU i).mp hc; tauto),
            funext fun ⟨i, hU⟩ ↦ by
              have hboth := (Finset.mem_filter.mp hU).2
              have hnc : i ∉ C := fun hc ↦ by have := (hCU i).mp hc; tauto
              simpa [ξOf, partFn, hnc, hU] using (hall i (Or.inl hboth.1)).symm⟩,
          by rintro ⟨rfl, rfl⟩ i _; dsimp only [ξOf, partFn]; split_ifs <;> rfl⟩
      simp only [halfSum, map_sum, matchingSubsetDual_tprod]; simp_rw [hiff]
      by_cases hδγ : δ = γ <;> simp [hδγ]
    have hCU_S : ∀ i, i ∈ C ↔ (M.left i ∈ S ↔ M.right i ∉ S) := fun i ↦ by simp [C]
    have hCU_Sc : ∀ i, i ∈ C ↔ (M.left i ∈ (Sᶜ : Set L) ↔ M.right i ∉ (Sᶜ : Set L)) := fun i ↦ by
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff]; tauto
    let Sub := contractionSubspace 𝕜 (⨂[𝕜] ℓ : S, V ℓ.1) (⨂[𝕜] ℓ : (Sᶜ : Set L), V ℓ.1)
      ((PiTensorProduct.subsetInsertEquiv 𝕜 V S).symm (matchingTensor 𝕜 V M r hr hdim))
    have hY_mem (δ : C → Fin r) : halfSum Sᶜ δ ∈ Sub := by
      refine (mem_contractionSubspace_iff _ _).mpr ⟨matchingSubsetDual M r hr hdim S (ξOf δ), ?_⟩
      rw [hsplit, contractApply_apply, TensorProduct.tmul_sum, map_sum]
      simp [tensorContraction_tmul_tmul, hdual hCU_S]
    have hli : LinearIndependent 𝕜 (fun δ : C → Fin r ↦ (⟨halfSum Sᶜ δ, hY_mem δ⟩ : Sub)) :=
      Fintype.linearIndependent_iff.mpr fun c hc δ' ↦ by
        have hv : ∑ δ : C → Fin r, c δ • halfSum Sᶜ δ = 0 := by simpa using congrArg Subtype.val hc
        simpa [map_sum, map_smul, hdual hCU_Sc] using
          congrArg (matchingSubsetDual M r hr hdim Sᶜ (ξOf δ')) hv
    rw [← hcard_idx]; exact hli.fintype_card_le_finrank

/-- General leaf-matching obstruction to containment of scaled unit tensor network varieties: if
every vertex of `T` cuts at most `1` pair of `M` while some vertex of `T'` pulls back under `π` to
cut at least `d` pairs of `M`, then `matchingTensor` lies in `TNS(r 𝒯̄)` while its braided image
along `(π, ϕ)` does not lie in `TNS((r^d - 1) 𝒯̄')`. -/
theorem exists_mem_tns_notMem_tns_of_leafMatching {L' : Type u'}
    (T : FullBinaryTree L) (T' : FullBinaryTree L')
    (V : L → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]
    (V' : L' → Type w') [∀ ℓ', AddCommGroup (V' ℓ')] [∀ ℓ', Module 𝕜 (V' ℓ')]
    (M : LeafMatching L) (π : L ≃ L') (ϕ : ∀ ℓ' : L', V (π.symm ℓ') ≃ₗ[𝕜] V' ℓ')
    {r d : ℕ} (hr : 2 ≤ r) (hdim : ∀ ℓ : L, (r : Cardinal) ≤ Module.rank 𝕜 (V ℓ))
    (hT : ∀ v : T.Vertex, M.crossingCount (T.descendantLeaves v) ≤ 1)
    (hT' : ∃ w : T'.Vertex, d ≤ M.crossingCount (π ⁻¹' T'.descendantLeaves w)) :
    ∃ t ∈ tns (scaleNetwork r (unitNetwork 𝕜 T V)),
      PiTensorProduct.braidCongr 𝕜 V V' π.symm ϕ t ∉
        tns (scaleNetwork (r ^ d - 1) (unitNetwork 𝕜 T' V')) := by
  have : Finite L := Finite.of_equiv _ T.leafEquiv.symm
  have hr1 : 1 ≤ r := Nat.one_le_of_lt hr
  refine ⟨matchingTensor 𝕜 V M r hr1 hdim, ?_, fun hmem ↦ ?_⟩
  · rw [mem_tns_iff_flatteningRank_le]; intro v
    rw [flatteningRank_matchingTensor, scaleNetwork_dimensionVec, unitNetwork_dimensionVec, mul_one]
    exact (Nat.pow_le_pow_right hr1 (hT v)).trans (by simp)
  · obtain ⟨w, hw⟩ := hT'
    have hle := (mem_tns_iff_flatteningRank_le _ _).mp hmem w
    rw [scaleNetwork_dimensionVec, unitNetwork_dimensionVec, mul_one,
      ← π.surjective.image_preimage (T'.descendantLeaves w), flatteningRank_braidCongr,
      flatteningRank_matchingTensor] at hle
    have := Nat.pow_le_pow_right hr1 hw; have := Nat.one_le_pow d r hr1; omega

end MatchingTensor

/-! ### 3. Hierarchical Subtree Embeddings and Descendant Leaf Decomposition -/

private def hierChildEmb (k : ℕ) (b : Bool) : Fin (2 ^ k) ↪ Fin (2 ^ (k + 1)) :=
  if b then
    ⟨fun i ↦ ⟨2 ^ k + i.1, by have := i.2; omega⟩,
      fun x y h ↦ Fin.ext (by have hv : 2 ^ k + x.1 = 2 ^ k + y.1 := congrArg Fin.val h; omega)⟩
  else
    ⟨fun i ↦ ⟨i.1, by have := i.2; omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
@[simp] private theorem val_hierChildEmb_false (k : ℕ) (i : Fin (2 ^ k)) :
    (hierChildEmb k false i).1 = i.1 := rfl
@[simp] private theorem val_hierChildEmb_true (k : ℕ) (i : Fin (2 ^ k)) :
    (hierChildEmb k true i).1 = 2 ^ k + i.1 := rfl
private theorem hierChildEmb_ne {k : ℕ} {b₁ b₂ : Bool} (hb : b₁ ≠ b₂)
    (i j : Fin (2 ^ k)) : hierChildEmb k b₁ i ≠ hierChildEmb k b₂ j := fun h ↦ by
  have hv := congrArg Fin.val h; have := i.2; have := j.2
  cases b₁ <;> cases b₂ <;> first | exact hb rfl | (simp at hv; omega)

private theorem subtreeAt_mapBinaryTreeShape_eq {α β : Type u} (f : α → β)
    (t : BinaryTreeShape α) (p : List Bool) :
    subtreeAt (mapBinaryTreeShape f t) p = (subtreeAt t p).map (mapBinaryTreeShape f) := by
  induction t generalizing p with
  | leaf _ => cases p <;> simp
  | branch _ _ ihl ihr => cases p with | nil => simp | cons b _ => cases b <;> simp [ihl, ihr]
private theorem subtreeAt_hierarchicalPlaneTree_cons (k : ℕ) (b : Bool) (q : List Bool) :
    subtreeAt (hierarchicalPlaneTree (k + 1)) (b :: q) =
      (subtreeAt (hierarchicalPlaneTree k) q).map (mapBinaryTreeShape (hierChildEmb k b)) := by
  rw [hierarchicalPlaneTree_succ]
  cases b <;> [rw [subtreeAt_branch_false]; rw [subtreeAt_branch_true]] <;>
    exact subtreeAt_mapBinaryTreeShape_eq _ _ q

private theorem descendantLeaves_hierarchicalTree_succ (k : ℕ)
    (v : (hierarchicalTree (k + 1)).Vertex) :
    (hierarchicalTree (k + 1)).descendantLeaves v = Set.univ ∨
      ∃ (b : Bool) (u : (hierarchicalTree k).Vertex),
        (hierarchicalTree (k + 1)).descendantLeaves v =
          hierChildEmb k b '' (hierarchicalTree k).descendantLeaves u := by
  revert v; rw [hierarchicalTree_def (k + 1), hierarchicalTree_def k]; intro v
  let hP1 := (isOrderedPlaneTree_hierarchicalPlaneTree (k + 1)).isPlaneTreeOn
  let hP0 := (isOrderedPlaneTree_hierarchicalPlaneTree k).isPlaneTreeOn
  obtain ⟨sub, hsub⟩ := Option.isSome_iff_exists.mp (isSome_subtreeAt_planeVertexCode v)
  cases hp : planeVertexCode v with
  | nil =>
    have hroot : v = (planeToFullBinaryTree (hierarchicalPlaneTree (k + 1)) hP1).root :=
      planeVertexCode_injective _ hP1 (hp.trans (planeVertexCode_root _ _).symm)
    exact Or.inl (by rw [hroot, FullBinaryTree.descendantLeaves_root])
  | cons b q =>
    rw [hp, subtreeAt_hierarchicalPlaneTree_cons] at hsub
    cases hq : subtreeAt (hierarchicalPlaneTree k) q with
    | none => rw [hq] at hsub; simp at hsub
    | some sub0 =>
      obtain ⟨u, hu⟩ := exists_planeVertex_of_subtreeAt (hierarchicalPlaneTree k) hP0 q hq
      have hv_sub : subtreeAt (hierarchicalPlaneTree (k + 1)) (planeVertexCode v) =
          some (mapBinaryTreeShape (hierChildEmb k b) sub0) := by
        rw [hp, subtreeAt_hierarchicalPlaneTree_cons, hq]; rfl
      refine Or.inr ⟨b, u, ?_⟩; rw [descendantLeaves_planeToFullBinaryTree_eq v hv_sub,
        descendantLeaves_planeToFullBinaryTree_eq u (hu.symm ▸ hq)]; ext x; simp [List.mem_map]
private theorem exists_descendantLeaves_hierarchicalTree_succ_child (k : ℕ) (b : Bool)
    (u : (hierarchicalTree k).Vertex) :
    ∃ v : (hierarchicalTree (k + 1)).Vertex,
      (hierarchicalTree (k + 1)).descendantLeaves v =
        hierChildEmb k b '' (hierarchicalTree k).descendantLeaves u := by
  revert u; rw [hierarchicalTree_def (k + 1), hierarchicalTree_def k]; intro u
  let hP1 := (isOrderedPlaneTree_hierarchicalPlaneTree (k + 1)).isPlaneTreeOn
  obtain ⟨sub0, hsub0⟩ := Option.isSome_iff_exists.mp (isSome_subtreeAt_planeVertexCode u)
  have hbr : subtreeAt (hierarchicalPlaneTree (k + 1)) (b :: planeVertexCode u) =
      some (mapBinaryTreeShape (hierChildEmb k b) sub0) := by
    rw [subtreeAt_hierarchicalPlaneTree_cons, hsub0]; rfl
  obtain ⟨v, hv⟩ := exists_planeVertex_of_subtreeAt (hierarchicalPlaneTree (k + 1)) hP1 _ hbr
  refine ⟨v, ?_⟩; rw [descendantLeaves_planeToFullBinaryTree_eq v (hv.symm ▸ hbr),
    descendantLeaves_planeToFullBinaryTree_eq u hsub0]; ext x; simp [List.mem_map]

/-! ### 4. Cherry Pigeonhole Lemma and Proposition 2.6 -/

private theorem exists_cherry_hierarchicalTree {k : ℕ} (hk : 1 ≤ k) (j : Fin (2 ^ (k - 1))) :
    ∃ v : (hierarchicalTree k).Vertex, ∀ x : Fin (2 ^ k),
      x ∈ (hierarchicalTree k).descendantLeaves v ↔ x.1 / 2 = j.1 := by
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨(hierarchicalTree 1).root, fun x ↦ ?_⟩; have := x.2; have := j.2
      simp only [FullBinaryTree.descendantLeaves_root, Set.mem_univ, true_iff]
      change x.1 / 2 = j.1; omega
    | succ m =>
      have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by simp [Nat.pow_succ]; ring
      have hp2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by simp [Nat.pow_succ]; ring
      have hj : j.1 < 2 * 2 ^ m := by simpa [hp] using j.2
      by_cases hlt : j.1 < 2 ^ m
      · obtain ⟨u, hu⟩ := ih (Nat.succ_pos m) ⟨j.1, hlt⟩
        obtain ⟨v, hv⟩ := exists_descendantLeaves_hierarchicalTree_succ_child (m + 1) false u
        refine ⟨v, fun x ↦ ?_⟩; rw [hv]; simp only [Set.mem_image]
        exact ⟨by rintro ⟨y, hy, rfl⟩; exact (hu y).mp hy,
          fun hx ↦ ⟨⟨x.1, by omega⟩, (hu ⟨x.1, by omega⟩).mpr hx, Fin.ext rfl⟩⟩
      · obtain ⟨u, hu⟩ := ih (Nat.succ_pos m) ⟨j.1 - 2 ^ m, by change j.1 - 2 ^ m < 2 ^ m; omega⟩
        obtain ⟨v, hv⟩ := exists_descendantLeaves_hierarchicalTree_succ_child (m + 1) true u
        refine ⟨v, fun x ↦ ?_⟩; rw [hv]; simp only [Set.mem_image]
        refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ?_⟩
        · subst hxy; have hyj := (hu y).mp hy
          simp only [val_hierChildEmb_true]; dsimp at hyj; omega
        · have := x.2; let y : Fin (2 ^ (m + 1)) := ⟨x.1 - 2 ^ (m + 1), by omega⟩
          exact ⟨y, (hu y).mpr (by dsimp [y]; omega), Fin.ext (by simp [y]; omega)⟩

/-- Cherry pigeonhole lemma: for `k ≥ 3` and any leaf permutation `π` of `Fin (2 ^ k)`, there
exists a `2`-pair matching `M` on `Fin (2 ^ k)` cutting at most `1` pair at every vertex of
`trainTrackTree (2 ^ k)` while cutting both pairs at the `π`-preimage of a cherry vertex of
`hierarchicalTree k` (`main.tex` lines 463–468). -/
theorem exists_trainTrack_matching_cut_two {k : ℕ} (hk : 3 ≤ k)
    (π : Fin (2 ^ k) ≃ Fin (2 ^ k)) :
    ∃ (M : LeafMatching (Fin (2 ^ k))) (v : (hierarchicalTree k).Vertex),
      (∀ w : (trainTrackTree (2 ^ k) (Nat.two_pow_pos k)).Vertex,
        M.crossingCount ((trainTrackTree (2 ^ k) (Nat.two_pow_pos k)).descendantLeaves w) ≤ 1) ∧
      2 ≤ M.crossingCount (π ⁻¹' (hierarchicalTree k).descendantLeaves v) := by
  have hpow4 : 4 ≤ 2 ^ (k - 1) := (show 4 = 2 ^ 2 by decide) ▸
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    cases k with | zero => omega | succ m => simp [Nat.pow_succ]; ring
  let z₀ : Fin (2 ^ k) := ⟨0, by omega⟩; let z₁ : Fin (2 ^ k) := ⟨2 ^ k - 1, by omega⟩
  obtain ⟨m, hm3, hmq0, hmq1⟩ : ∃ m < 3, m ≠ (π z₀).1 / 2 ∧ m ≠ (π z₁).1 / 2 := by
    by_cases h0 : 0 ≠ (π z₀).1 / 2 ∧ 0 ≠ (π z₁).1 / 2
    · exact ⟨0, by decide, h0⟩
    · by_cases h1 : 1 ≠ (π z₀).1 / 2 ∧ 1 ≠ (π z₁).1 / 2
      · exact ⟨1, by decide, h1⟩
      · exact ⟨2, by decide, by omega, by omega⟩
  obtain ⟨v, hv⟩ := @exists_cherry_hierarchicalTree k (by omega) ⟨m, by omega⟩
  let a : Fin (2 ^ k) := π.symm ⟨2 * m, by omega⟩
  let b : Fin (2 ^ k) := π.symm ⟨2 * m + 1, by omega⟩
  have hab : a ≠ b := fun h ↦ by
    have hv' := congrArg Fin.val (π.symm.injective h); dsimp at hv'; omega
  have ha_in : a ∈ π ⁻¹' (hierarchicalTree k).descendantLeaves v :=
    (hv (π a)).mpr (by dsimp [a]; rw [π.apply_symm_apply]; dsimp; omega)
  have hb_in : b ∈ π ⁻¹' (hierarchicalTree k).descendantLeaves v :=
    (hv (π b)).mpr (by dsimp [b]; rw [π.apply_symm_apply]; dsimp; omega)
  have hz0_out : z₀ ∉ π ⁻¹' (hierarchicalTree k).descendantLeaves v :=
    fun h ↦ hmq0 ((hv (π z₀)).mp h).symm
  have hz1_out : z₁ ∉ π ⁻¹' (hierarchicalTree k).descendantLeaves v :=
    fun h ↦ hmq1 ((hv (π z₁)).mp h).symm
  let x : Fin (2 ^ k) := min a b; let y : Fin (2 ^ k) := max a b
  have hx_in : x ∈ π ⁻¹' (hierarchicalTree k).descendantLeaves v :=
    (min_choice a b).elim (fun h ↦ by change x = _ at h; exact h ▸ ha_in)
      (fun h ↦ by change x = _ at h; exact h ▸ hb_in)
  have hy_in : y ∈ π ⁻¹' (hierarchicalTree k).descendantLeaves v :=
    (max_choice a b).elim (fun h ↦ by change y = _ at h; exact h ▸ ha_in)
      (fun h ↦ by change y = _ at h; exact h ▸ hb_in)
  have hx_pos : 0 < x.1 := Nat.pos_of_ne_zero fun h0 ↦ hz0_out ((Fin.ext h0 : x = z₀) ▸ hx_in)
  have hxy_lt : x.1 < y.1 := Fin.lt_def.mp (min_lt_max.mpr hab)
  have hy_lt : y.1 < 2 ^ k - 1 := by
    have := y.2; have : y.1 ≠ 2 ^ k - 1 := fun h1 ↦ hz1_out ((Fin.ext h1 : y = z₁) ▸ hy_in); omega
  let ep (p : Fin 2 × Bool) : Fin (2 ^ k) :=
    if p.1.1 = 0 then (if p.2 then x else z₀) else (if p.2 then z₁ else y)
  let M : LeafMatching (Fin (2 ^ k)) :=
    ⟨2, ep, fun ⟨⟨i₁, hi₁⟩, s₁⟩ ⟨⟨i₂, hi₂⟩, s₂⟩ h ↦ by
      have hv' : (ep (⟨i₁, hi₁⟩, s₁)).1 = (ep (⟨i₂, hi₂⟩, s₂)).1 := congrArg Fin.val h
      rcases i₁ with _ | _ | _ <;> rcases i₂ with _ | _ | _ <;>
        cases s₁ <;> cases s₂ <;> dsimp [ep, z₀, z₁] at hv' <;> first | rfl | omega⟩
  have hM_cut (S : Set (Fin (2 ^ k))) [DecidablePred (· ∈ S)] :
      M.crossingCount S =
        (if z₀ ∈ S ↔ x ∉ S then 1 else 0) + (if y ∈ S ↔ z₁ ∉ S then 1 else 0) := by
    rw [M.crossingCount_def, Finset.card_filter, Fin.sum_univ_two]; rfl
  refine ⟨M, v, fun w ↦ ?_, ?_⟩
  · let TT := trainTrackTree (2 ^ k) (Nat.two_pow_pos k)
    rcases Finset.mem_union.mp (TT.nodes_union_leafVertices ▸ Finset.mem_univ w) with hnode | hleaf
    · obtain ⟨ℓ, _, hdesc⟩ := exists_iic_of_mem_nodes_trainTrackTree (Nat.two_pow_pos k) hnode
      classical rw [hdesc, hM_cut]; simp only [Set.mem_Iic, Fin.le_def, z₀, z₁]; split_ifs <;> omega
    · have hw_eq : w = TT.leafVertex (TT.leafEquivFinset.symm ⟨w, hleaf⟩) := by
        simpa using TT.coe_leafEquivFinset_apply (TT.leafEquivFinset.symm ⟨w, hleaf⟩)
      rw [hw_eq, TT.descendantLeaves_leafVertex]; exact M.crossingCount_singleton_le_one _
  · classical rw [hM_cut]; simp [hz0_out, hz1_out, hx_in, hy_in]

/-- Proposition 2.6: for `k ≥ 3` and `r ≥ 2`, the variety `TNS(r T𝒯̄_{2^k})` is not contained in
`TNS((r^2 - 1) H𝒯̄_k)` under any leaf bijection `π` and slotwise linear equivalences `ϕ`, provided
each leaf space has `𝕜`-dimension at least `r` (`main.tex` lines 463–468). -/
theorem not_tns_trainTrack_subset_hierarchical_pred {𝕜 : Type v} [Field 𝕜] {k : ℕ} (hk : 3 ≤ k)
    {r : ℕ} (hr : 2 ≤ r)
    (V : Fin (2 ^ k) → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]
    (V' : Fin (2 ^ k) → Type w') [∀ ℓ', AddCommGroup (V' ℓ')] [∀ ℓ', Module 𝕜 (V' ℓ')]
    (π : Fin (2 ^ k) ≃ Fin (2 ^ k)) (ϕ : ∀ ℓ', V (π.symm ℓ') ≃ₗ[𝕜] V' ℓ')
    (hdim : ∀ ℓ, (r : Cardinal) ≤ Module.rank 𝕜 (V ℓ)) :
    ¬ (PiTensorProduct.braidCongr 𝕜 V V' π.symm ϕ ''
        tns (scaleNetwork r (trainTrackNetwork 𝕜 (2 ^ k) (Nat.two_pow_pos k) V)) ⊆
      tns (scaleNetwork (r ^ 2 - 1) (hierarchicalNetwork 𝕜 k V'))) := by
  intro hsub; obtain ⟨M, v, hTT, hHT⟩ := exists_trainTrack_matching_cut_two hk π
  rw [trainTrackNetwork_def, hierarchicalNetwork_def] at hsub
  obtain ⟨t, ht, hnt⟩ := exists_mem_tns_notMem_tns_of_leafMatching
    (trainTrackTree (2 ^ k) (Nat.two_pow_pos k)) (hierarchicalTree k) V V' M π ϕ hr hdim hTT
    ⟨v, hHT⟩
  exact hnt (hsub ⟨t, ht, rfl⟩)

/-- Identity-permutation specialization of Proposition 2.6: for `k ≥ 3` and `r ≥ 2`,
`TNS(r T𝒯̄_{2^k}) ⊈ TNS((r^2 - 1) H𝒯̄_k)` (`main.tex` lines 463–468). -/
theorem not_tns_trainTrack_subset_hierarchical_pred_id {𝕜 : Type v} [Field 𝕜] {k : ℕ} (hk : 3 ≤ k)
    {r : ℕ} (hr : 2 ≤ r)
    (V : Fin (2 ^ k) → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]
    (hdim : ∀ ℓ, (r : Cardinal) ≤ Module.rank 𝕜 (V ℓ)) :
    ¬ (tns (scaleNetwork r (trainTrackNetwork 𝕜 (2 ^ k) (Nat.two_pow_pos k) V)) ⊆
        tns (scaleNetwork (r ^ 2 - 1) (hierarchicalNetwork 𝕜 k V))) := by
  intro hsub; refine not_tns_trainTrack_subset_hierarchical_pred hk hr V V (Equiv.refl _)
    (fun ℓ ↦ LinearEquiv.refl 𝕜 (V ℓ)) hdim ?_
  dsimp only [Equiv.refl_symm]; rw [PiTensorProduct.braidCongr_refl]
  rintro _ ⟨t, ht, rfl⟩; exact hsub ht

/-! ### 5. Inductive Median Matching Cut and Theorem 2.5 (Hackbusch Conjecture) -/

private def hierQuadEmb (k : ℕ) (a : Fin 4) : Fin (2 ^ k) ↪ Fin (2 ^ (k + 2)) :=
  (hierChildEmb k (decide (a.1 % 2 = 1))).trans (hierChildEmb (k + 1) (decide (2 ≤ a.1)))
private theorem hierQuadEmb_disjoint {k : ℕ} {a b : Fin 4} (hab : a ≠ b)
    (i j : Fin (2 ^ k)) : hierQuadEmb k a i ≠ hierQuadEmb k b j := fun h ↦ by
  dsimp only [hierQuadEmb, Function.Embedding.trans_apply] at h
  by_cases h1 : decide (2 ≤ a.1) = decide (2 ≤ b.1)
  · rw [h1] at h; have hin := (hierChildEmb (k + 1) _).injective h
    by_cases h2 : decide (a.1 % 2 = 1) = decide (b.1 % 2 = 1)
    · have ha := a.2; have hb := b.2; have hne : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
      revert h1 h2; simp only [decide_eq_decide]; omega
    · exact hierChildEmb_ne h2 i j hin
  · exact hierChildEmb_ne h1 _ _ h
private theorem descendantLeaves_hierarchicalTree_add_two (k : ℕ)
    (v : (hierarchicalTree (k + 2)).Vertex) :
    (hierarchicalTree (k + 2)).descendantLeaves v = Set.univ ∨
      (∃ b : Bool, (hierarchicalTree (k + 2)).descendantLeaves v =
        Set.range (hierChildEmb (k + 1) b)) ∨
      ∃ (d : Fin 4) (w : (hierarchicalTree k).Vertex),
        (hierarchicalTree (k + 2)).descendantLeaves v =
          hierQuadEmb k d '' (hierarchicalTree k).descendantLeaves w := by
  rcases descendantLeaves_hierarchicalTree_succ (k + 1) v with huniv | ⟨b₁, u, hu⟩
  · exact Or.inl huniv
  · rcases descendantLeaves_hierarchicalTree_succ k u with hu0 | ⟨b₂, w, hw⟩
    · exact Or.inr (Or.inl ⟨b₁, by rw [hu, hu0, Set.image_univ]⟩)
    · refine Or.inr (Or.inr ?_)
      cases b₁ <;> cases b₂ <;>
        [refine ⟨0, w, ?_⟩; refine ⟨1, w, ?_⟩; refine ⟨2, w, ?_⟩; refine ⟨3, w, ?_⟩] <;>
        (rw [hu, hw, ← Set.image_comp]; rfl)
private theorem preimage_hierQuadEmb_range_child (k : ℕ) (a : Fin 4) (b : Bool) :
    hierQuadEmb k a ⁻¹' Set.range (hierChildEmb (k + 1) b) = Set.univ ∨
      hierQuadEmb k a ⁻¹' Set.range (hierChildEmb (k + 1) b) = ∅ := by
  by_cases hb : decide (2 ≤ a.1) = b
  · exact Or.inl (Set.ext fun i ↦ by simp [hierQuadEmb, hb])
  · refine Or.inr (Set.ext fun i ↦ ?_)
    simp only [Set.mem_preimage, Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
    intro u h; exact hierChildEmb_ne (Ne.symm hb) u _ h
private theorem exists_median_fin4 (p : Fin 4 → ℕ)
    (h01 : p 0 ≠ p 1) (h02 : p 0 ≠ p 2) (h12 : p 1 ≠ p 2) :
    ∃ a b c : Fin 4, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ p b < p a ∧ p a < p c := by
  by_cases c01 : p 0 < p 1 <;> by_cases c12 : p 1 < p 2 <;> by_cases c02 : p 0 < p 2
  · exact ⟨1, 0, 2, by decide, by decide, by decide, c01, c12⟩
  · omega
  · exact ⟨2, 0, 1, by decide, by decide, by decide, c02, by omega⟩
  · exact ⟨0, 2, 1, by decide, by decide, by decide, by omega, c01⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, by omega, c02⟩
  · exact ⟨2, 1, 0, by decide, by decide, by decide, c12, by omega⟩
  · omega
  · exact ⟨1, 2, 0, by decide, by decide, by decide, by omega, by omega⟩
private theorem exists_singlePair_hierarchical_cut {k : ℕ} (hk : 1 ≤ k) (f : Fin (2 ^ k) ↪ ℕ) :
    ∃ (M : LeafMatching (Fin (2 ^ k))) (x₀ : Fin (2 ^ k)),
      (∀ v : (hierarchicalTree k).Vertex,
        M.crossingCount ((hierarchicalTree k).descendantLeaves v) ≤ 1) ∧
      (∃ y₀ : Fin (2 ^ k), f x₀ < f y₀) ∧
      1 ≤ M.crossingCount {z : Fin (2 ^ k) | f z ≤ f x₀} := by
  have h2 : 2 ≤ 2 ^ k := (show 2 = 2 ^ 1 by decide) ▸ Nat.pow_le_pow_right (by decide) hk
  let u₀ : Fin (2 ^ k) := ⟨0, by omega⟩; let u₁ : Fin (2 ^ k) := ⟨1, by omega⟩
  have hf01 : f u₀ ≠ f u₁ := fun h ↦ Fin.ne_of_val_ne (by dsimp [u₀, u₁]; omega) (f.injective h)
  let x₀ : Fin (2 ^ k) := if f u₀ < f u₁ then u₀ else u₁
  let y₀ : Fin (2 ^ k) := if f u₀ < f u₁ then u₁ else u₀
  have hlt : f x₀ < f y₀ := by dsimp [x₀, y₀]; split_ifs <;> omega
  have hne : x₀ ≠ y₀ := fun h ↦ (ne_of_lt hlt) (congrArg f h)
  let M₀ : LeafMatching (Fin (2 ^ k)) := ⟨0, fun p ↦ p.1.elim0, fun p _ _ ↦ p.1.elim0⟩
  let M := M₀.insertPair x₀ y₀ hne (fun p ↦ p.1.elim0) (fun p ↦ p.1.elim0)
  refine ⟨M, x₀, fun _ ↦ (M.crossingCount_le_numPairs _).trans le_rfl, ⟨y₀, hlt⟩, ?_⟩
  classical
  have h0 := Nat.eq_zero_of_le_zero (M₀.crossingCount_le_numPairs {z | f z ≤ f x₀})
  rw [LeafMatching.crossingCount_insertPair, h0]; simp [Nat.not_le_of_gt hlt]

/-- Inductive matching-cut lemma for `H𝒯_k`: for every `k ≥ 1` and every injection
`f : Fin (2 ^ k) ↪ ℕ`, there exist a leaf matching `M` on `Fin (2 ^ k)` and a leaf `x₀` such that
`M` crosses at most `1` pair at every vertex of `hierarchicalTree k`, `f x₀` is non-maximal, and
the sublevel set `{z | f z ≤ f x₀}` crosses at least `(k + 1) / 2` pairs of `M`
(`main.tex` lines 453–461). -/
theorem exists_hierarchical_matching_cut :
    ∀ (k : ℕ), 1 ≤ k → ∀ f : Fin (2 ^ k) ↪ ℕ,
      ∃ (M : LeafMatching (Fin (2 ^ k))) (x₀ : Fin (2 ^ k)),
        (∀ v : (hierarchicalTree k).Vertex,
          M.crossingCount ((hierarchicalTree k).descendantLeaves v) ≤ 1) ∧
        (∃ y₀ : Fin (2 ^ k), f x₀ < f y₀) ∧
        (k + 1) / 2 ≤ M.crossingCount {z : Fin (2 ^ k) | f z ≤ f x₀}
  | 0, hk, _ => by omega
  | 1, _, f => exists_singlePair_hierarchical_cut le_rfl f
  | 2, _, f => exists_singlePair_hierarchical_cut (by decide) f
  | m + 3, _, f => by
    let k := m + 1
    choose Md xd hHT hy_gt hcut_ih using fun d : Fin 4 ↦
      exists_hierarchical_matching_cut k (Nat.succ_pos m) ((hierQuadEmb k d).trans f)
    have hp_ne (d₁ d₂ : Fin 4) (hd : d₁ ≠ d₂) :
        f (hierQuadEmb k d₁ (xd d₁)) ≠ f (hierQuadEmb k d₂ (xd d₂)) := fun hpeq ↦
      hierQuadEmb_disjoint hd (xd _) (xd _) (f.injective hpeq)
    obtain ⟨a, b, c, hab, hac, hbc, hba_lt, hac_lt⟩ :=
      exists_median_fin4 (fun d ↦ f (hierQuadEmb k d (xd d)))
        (hp_ne 0 1 (by decide)) (hp_ne 0 2 (by decide)) (hp_ne 1 2 (by decide))
    obtain ⟨yc, hyc⟩ := hy_gt c
    let xb' := hierQuadEmb k b (xd b); let xa' := hierQuadEmb k a (xd a)
    let yc' := hierQuadEmb k c yc
    let M' := ((Md a).map (hierQuadEmb k a)).insertPair xb' yc' (hierQuadEmb_disjoint hbc (xd b) yc)
      (fun q h ↦ hierQuadEmb_disjoint hab ((Md a).endpoints q) (xd b) h)
      (fun q h ↦ hierQuadEmb_disjoint hac ((Md a).endpoints q) yc h)
    refine ⟨M', xa', fun v ↦ ?_, ⟨yc', lt_trans hac_lt hyc⟩, ?_⟩
    · classical
      rw [LeafMatching.crossingCount_insertPair, LeafMatching.crossingCount_map]
      rcases descendantLeaves_hierarchicalTree_add_two k v with huniv | ⟨s, hs⟩ | ⟨d, w, hdw⟩
      · rw [huniv, Set.preimage_univ]; simp
      · rw [hs]
        rcases preimage_hierQuadEmb_range_child k a s with h1 | h1 <;>
          { rw [h1]; simp; split_ifs <;> omega }
      · rw [hdw]
        by_cases hda : d = a
        · subst hda; rw [Set.preimage_image_eq _ (hierQuadEmb k d).injective]
          have hnb : xb' ∉ hierQuadEmb k d '' (hierarchicalTree k).descendantLeaves w := by
            rintro ⟨u, _, hu⟩; exact hierQuadEmb_disjoint hab.symm (xd b) u hu.symm
          have hnc : yc' ∉ hierQuadEmb k d '' (hierarchicalTree k).descendantLeaves w := by
            rintro ⟨u, _, hu⟩; exact hierQuadEmb_disjoint hac.symm yc u hu.symm
          simpa [hnb, hnc] using hHT d w
        · have hemp : hierQuadEmb k a ⁻¹'
              (hierQuadEmb k d '' (hierarchicalTree k).descendantLeaves w) = ∅ := by
            ext i; simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
            rintro ⟨j, _, hij⟩; exact hierQuadEmb_disjoint (Ne.symm hda) i j hij.symm
          rw [hemp]; simp; split_ifs <;> omega
    · classical
      change (k + 2 + 1) / 2 ≤ M'.crossingCount {z : Fin (2 ^ (k + 2)) | f z ≤ f xa'}
      rw [LeafMatching.crossingCount_insertPair, LeafMatching.crossingCount_map]
      have hcut_a : (k + 1) / 2 ≤ (Md a).crossingCount
          (hierQuadEmb k a ⁻¹' {z : Fin (2 ^ (k + 2)) | f z ≤ f xa'}) := hcut_ih a
      have hxb_in : f xb' ≤ f xa' := le_of_lt hba_lt
      have hyc_out : ¬ f yc' ≤ f xa' := Nat.not_le_of_gt (lt_trans hac_lt hyc)
      simp only [Set.mem_ofPred_eq, hxb_in, hyc_out, not_false_eq_true, ↓reduceIte]; omega

/-- Theorem 2.5 (Hackbusch Conjecture): for `k ≥ 1` and `r ≥ 2` (with `(k + 1) / 2 = ⌈k / 2⌉`),
`TNS(r H𝒯̄_k)` is not contained in `TNS((r^((k + 1) / 2) - 1) T𝒯̄_{2^k})` under any leaf bijection
`π` and slotwise linear equivalences `ϕ`, provided each leaf space has `𝕜`-dimension at least `r`
(`main.tex` lines 453–461). -/
theorem hackbusch_conjecture_not_subset {𝕜 : Type v} [Field 𝕜] {k : ℕ} (hk : 1 ≤ k)
    {r : ℕ} (hr : 2 ≤ r)
    (V : Fin (2 ^ k) → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]
    (V' : Fin (2 ^ k) → Type w') [∀ ℓ', AddCommGroup (V' ℓ')] [∀ ℓ', Module 𝕜 (V' ℓ')]
    (π : Fin (2 ^ k) ≃ Fin (2 ^ k)) (ϕ : ∀ ℓ', V (π.symm ℓ') ≃ₗ[𝕜] V' ℓ')
    (hdim : ∀ ℓ, (r : Cardinal) ≤ Module.rank 𝕜 (V ℓ)) :
    ¬ (PiTensorProduct.braidCongr 𝕜 V V' π.symm ϕ ''
        tns (scaleNetwork r (hierarchicalNetwork 𝕜 k V)) ⊆
      tns (scaleNetwork (r ^ ((k + 1) / 2) - 1)
        (trainTrackNetwork 𝕜 (2 ^ k) (Nat.two_pow_pos k) V'))) := by
  intro hsub
  let f : Fin (2 ^ k) ↪ ℕ := ⟨fun i ↦ (π i).1, fun _ _ h ↦ π.injective (Fin.ext h)⟩
  obtain ⟨M, x₀, hHT, _, hcut⟩ := exists_hierarchical_matching_cut k hk f
  obtain ⟨w, hw⟩ := exists_descendantLeaves_trainTrackTree_eq_iic (Nat.two_pow_pos k) (π x₀)
  have hpre : π ⁻¹' (trainTrackTree (2 ^ k) (Nat.two_pow_pos k)).descendantLeaves w =
      {z : Fin (2 ^ k) | f z ≤ f x₀} := by
    rw [hw]; ext z; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, Fin.le_def, f]; rfl
  rw [hierarchicalNetwork_def, trainTrackNetwork_def] at hsub
  obtain ⟨t, ht, hnt⟩ := exists_mem_tns_notMem_tns_of_leafMatching
    (hierarchicalTree k) (trainTrackTree (2 ^ k) (Nat.two_pow_pos k)) V V' M π ϕ hr hdim hHT
    ⟨w, hpre ▸ hcut⟩
  exact hnt (hsub ⟨t, ht, rfl⟩)

/-- Identity-permutation specialization of Theorem 2.5 (Hackbusch Conjecture): for `k ≥ 1` and
`r ≥ 2`, `TNS(r H𝒯̄_k) ⊈ TNS((r^((k + 1) / 2) - 1) T𝒯̄_{2^k})` (`main.tex` lines 453–461). -/
theorem hackbusch_conjecture_not_subset_id {𝕜 : Type v} [Field 𝕜] {k : ℕ} (hk : 1 ≤ k)
    {r : ℕ} (hr : 2 ≤ r)
    (V : Fin (2 ^ k) → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]
    (hdim : ∀ ℓ, (r : Cardinal) ≤ Module.rank 𝕜 (V ℓ)) :
    ¬ (tns (scaleNetwork r (hierarchicalNetwork 𝕜 k V)) ⊆
        tns (scaleNetwork (r ^ ((k + 1) / 2) - 1)
          (trainTrackNetwork 𝕜 (2 ^ k) (Nat.two_pow_pos k) V))) := by
  intro hsub; refine hackbusch_conjecture_not_subset hk hr V V (Equiv.refl _)
    (fun ℓ ↦ LinearEquiv.refl 𝕜 (V ℓ)) hdim ?_
  dsimp only [Equiv.refl_symm]; rw [PiTensorProduct.braidCongr_refl]
  rintro _ ⟨t, ht, rfl⟩; exact hsub ht

end Papers.arxiv_2601_19805
