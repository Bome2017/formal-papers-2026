module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang-Chao Wan, Yi Wang, "Perturbation of
   the largest matching root of hypergraphs", arXiv:2605.14882,
   https://arxiv.org/abs/2605.14882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.SpectralTensor
public import PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius

/-!
# Adjacency Spectral Radius, Perron Vectors, and the Li–Shao–Qi Edge-Moving Theorem

This module formalizes the spectral theory of uniform hypergraphs on arbitrary ground vertex types
`V` with finite vertex sets `V(H)` and proves the Li–Shao–Qi edge-moving strict spectral radius
inequality under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2605.14882»`:
- **Vertex-subtype restriction & finite-vertex-set spectral radius**: `onVertexSubtype`,
  `onVertexSubtypeIso`, `isUniform_onVertexSubtype_iff`, `isConnected_onVertexSubtype_iff`,
  `adjHypermatrix`, `hypergraphSpectralRadius`, `hypergraphSpectralRadius_nonneg`,
  `hypergraphSpectralRadius_eq_zero_of_edgeSet_empty`,
  `hypergraphSpectralRadius_pos_of_edgeSet_nonempty`,
  `hypergraphSpectralRadius_eq_spectralRadius_of_univ`, `Iso.hypergraphSpectralRadius_eq`,
  `norm_le_hypergraphSpectralRadius_of_isEigenvalue`, `isEigenvalue_hypergraphSpectralRadius`,
  `isGreatest_norm_eigenvalues_hypergraphSpectralRadius`.
- **Subhypergraph monotonicity & strict connected inequality**:
  `isWeaklyIrreducible_adjHypermatrix_iff_isConnected`, `hypergraphSpectralRadius_mono`,
  `hypergraphSpectralRadius_lt_of_isSubhypergraph_ne`.
- **Perron vectors**: `IsPerronVector`, `exists_isPerronVector`, `IsPerronVector.pos`,
  `IsPerronVector.contract_eq`, `IsPerronVector.unique_up_to_pos_smul`.
- **Edge-moving operation & strict spectral radius increase**: `IsEdgeMove`,
  `IsEdgeMove.isUniform_iff`, `isEdgeMove_const_vertex`,
  `hypergraphSpectralRadius_lt_of_isEdgeMove`.

## Source correspondence

`MatchingII-pert20260514.tex` (Section 2.2, lines 904–959):
- Adjacency tensor `𝒜(H)` and spectral radius `ρ(H)` (lines 921–935): `onVertexSubtype`,
  `adjHypermatrix`, `hypergraphSpectralRadius`, `Iso.hypergraphSpectralRadius_eq`,
  `isGreatest_norm_eigenvalues_hypergraphSpectralRadius`.
- Perron–Frobenius vector of a connected `k`-graph (lines 936–939): `IsPerronVector`,
  `exists_isPerronVector`, `IsPerronVector.contract_eq`, `IsPerronVector.unique_up_to_pos_smul`.
- Edge-moving operation and Theorem 2.2 (lines 942–958): `IsEdgeMove`,
  `IsEdgeMove.isUniform_iff`, `hypergraphSpectralRadius_lt_of_isEdgeMove`.

## Formalization notes

None.
-/

public section

open scoped Finset Hypergraph

namespace Papers.arxiv_2605_14882

/-! ### Section 1: Vertex-subtype restriction and general finite-vertex-set spectral radius -/

section VertexSubtypeAndSpectralRadius

variable {V : Type*}

/-- Restricts a hypergraph `H : Hypergraph V` to its vertex subtype `V(H)` with `Set.univ` vertex
set and hyperedges corresponding via `Subtype.val '' ·` to `E(H)`. -/
@[expose, nolint defsWithUnderscore]
def onVertexSubtype (H : Hypergraph V) : Hypergraph V(H) where
  vertexSet := Set.univ
  edgeSet := {s : Set V(H) | (Subtype.val '' s) ∈ E(H)}
  subset_vertexSet_of_mem_edgeSet' := by intro _ _; exact Set.subset_univ _
lemma onVertexSubtype_def (H : Hypergraph V) :
    onVertexSubtype H =
      { vertexSet := Set.univ
        edgeSet := {s : Set V(H) | (Subtype.val '' s) ∈ E(H)}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl
@[simp, grind =] theorem onVertexSubtype_vertexSet (H : Hypergraph V) :
    V(onVertexSubtype H) = Set.univ := rfl
theorem onVertexSubtype_edgeSet (H : Hypergraph V) :
    E(onVertexSubtype H) = {s : Set V(H) | (Subtype.val '' s) ∈ E(H)} := rfl
@[simp, grind =] theorem mem_onVertexSubtype_edgeSet_iff {H : Hypergraph V} {s : Set V(H)} :
    s ∈ E(onVertexSubtype H) ↔ (Subtype.val '' s) ∈ E(H) := Iff.rfl

/-- Preimage under `Subtype.val : V(H) → V` maps subsets `e ⊆ V(H)` into `E(onVertexSubtype H)`
iff `e ∈ E(H)`. -/
theorem preimage_val_mem_onVertexSubtype_edgeSet_iff {H : Hypergraph V} {e : Set V}
    (he : e ⊆ V(H)) : (Subtype.val ⁻¹' e : Set V(H)) ∈ E(onVertexSubtype H) ↔ e ∈ E(H) := by
  rw [mem_onVertexSubtype_edgeSet_iff, Subtype.image_preimage_coe, Set.inter_eq_right.mpr he]

/-- Forward image under `Subtype.val` maps `E(onVertexSubtype H)` onto `E(H)`. -/
theorem image_val_onVertexSubtype_edgeSet (H : Hypergraph V) :
    (Set.image (Subtype.val : V(H) → V)) '' E(onVertexSubtype H) = E(H) := by
  ext e; simp only [Set.mem_image, mem_onVertexSubtype_edgeSet_iff]
  refine ⟨fun ⟨_, hs, hse⟩ ↦ hse ▸ hs, fun he ↦ ⟨Subtype.val ⁻¹' e, ?_, ?_⟩⟩
  · rwa [Subtype.image_preimage_coe, Set.inter_eq_right.mpr (H.subset_vertexSet_of_mem_edgeSet he)]
  · rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr (H.subset_vertexSet_of_mem_edgeSet he)]

/-- Forward image under `Subtype.val : V(H) → V` bijects `E(onVertexSubtype H)` onto `E(H)`. -/
theorem bijOn_image_val_onVertexSubtype_edgeSet (H : Hypergraph V) :
    Set.BijOn (Set.image (Subtype.val : V(H) → V)) E(onVertexSubtype H) E(H) :=
  ⟨fun _ hs ↦ mem_onVertexSubtype_edgeSet_iff.mp hs,
   fun _ _ _ _ h ↦ Set.image_injective.mpr Subtype.val_injective h,
   fun _ he ↦ image_val_onVertexSubtype_edgeSet H ▸ he⟩

/-- The canonical hypergraph isomorphism between `onVertexSubtype H` and `H`. -/
@[expose, nolint defsWithUnderscore]
def onVertexSubtypeIso (H : Hypergraph V) : (onVertexSubtype H).Iso H where
  toEquiv := Equiv.Set.univ V(H)
  map_edgeSet' := by
    let e₀ : V(onVertexSubtype H) ≃ V(H) := Equiv.Set.univ V(H)
    have hmap : Hypergraph.mapSet e₀ = Set.image Subtype.val := funext fun s ↦ by
      rw [Hypergraph.mapSet_def]; congr 1
      change Subtype.val '' (Subtype.val ⁻¹' s : Set ↥(Set.univ : Set V(H))) = s
      rw [Subtype.image_preimage_coe, Set.univ_inter]
    change Hypergraph.mapSet e₀ '' E(onVertexSubtype H) = E(H)
    rw [hmap]; exact image_val_onVertexSubtype_edgeSet H
lemma onVertexSubtypeIso_def (H : Hypergraph V) :
    (onVertexSubtypeIso H).toEquiv = Equiv.Set.univ V(H) := rfl
@[simp, grind =] theorem onVertexSubtypeIso_toEquiv (H : Hypergraph V) :
    (onVertexSubtypeIso H).toEquiv = Equiv.Set.univ V(H) := rfl

/-- `onVertexSubtype H` is `k`-uniform if and only if `H` is `k`-uniform. -/
@[simp, grind =] theorem isUniform_onVertexSubtype_iff {H : Hypergraph V} {k : ℕ} :
    (onVertexSubtype H).IsUniform k ↔ H.IsUniform k := (onVertexSubtypeIso H).isUniform_iff
/-- `onVertexSubtype H` is connected if and only if `H` is connected. -/
@[simp, grind =] theorem isConnected_onVertexSubtype_iff {H : Hypergraph V} :
    (onVertexSubtype H).IsConnected ↔ H.IsConnected := (onVertexSubtypeIso H).isConnected_iff
/-- `onVertexSubtype H` has the same hyperedge count as `H`. -/
@[simp, grind =] theorem size_onVertexSubtype (H : Hypergraph V) :
    (onVertexSubtype H).size = H.size := (onVertexSubtypeIso H).size_eq
/-- `onVertexSubtype H` has the same vertex count as `H`. -/
@[simp, grind =] theorem order_onVertexSubtype (H : Hypergraph V) :
    (onVertexSubtype H).order = H.order := (onVertexSubtypeIso H).order_eq

private noncomputable def subsetToFinset {H : Hypergraph V} [Fintype V(H)] (s : Set V) :
    Finset V(H) := by classical exact Finset.univ.filter (fun w : V(H) ↦ w.1 ∈ s)
private lemma image_val_subsetToFinset {H : Hypergraph V} [Fintype V(H)] {s : Set V}
    (hs : s ⊆ V(H)) : Subtype.val '' (subsetToFinset (H := H) s : Set V(H)) = s := by
  classical ext z; simp only [subsetToFinset, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨w, hw, hzw⟩ ↦ hzw ▸ hw, fun hz ↦ ⟨⟨z, hs hz⟩, hz, rfl⟩⟩
private lemma mem_subsetToFinset_iff {H : Hypergraph V} [Fintype V(H)] {s : Set V} {w : V(H)} :
    w ∈ subsetToFinset (H := H) s ↔ w.1 ∈ s := by classical simp [subsetToFinset]

/-- The Cooper–Dutle order-`k` adjacency hypermatrix `𝒜(H)` of `H` indexed by `V(H)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def adjHypermatrix (k : ℕ) (H : Hypergraph V) : Hypermatrix k V(H) ℝ :=
  (onVertexSubtype H).adjTensor k
lemma adjHypermatrix_def (k : ℕ) (H : Hypergraph V) :
    adjHypermatrix k H = (onVertexSubtype H).adjTensor k := rfl
@[simp, grind =] theorem adjHypermatrix_apply (k : ℕ) (H : Hypergraph V) (m : Fin k → V(H)) :
    adjHypermatrix k H m = by classical exact
      if (Subtype.val '' Set.range m) ∈ E(H) then 1 / ((k - 1).factorial : ℝ) else 0 := rfl
/-- `adjHypermatrix k H` is mode-symmetric. -/
theorem isSymmetric_adjHypermatrix (k : ℕ) (H : Hypergraph V) :
    (adjHypermatrix k H).IsSymmetric := (onVertexSubtype H).isSymmetric_adjTensor k
/-- `adjHypermatrix k H` is entrywise nonnegative. -/
theorem isNonneg_adjHypermatrix (k : ℕ) (H : Hypergraph V) :
    (adjHypermatrix k H).IsNonneg := (onVertexSubtype H).isNonneg_adjTensor k

/-- The order-`k` adjacency spectral radius `ρ(H)` of `H : Hypergraph V`: equal to the spectral
radius of `adjHypermatrix k H` when `V(H)` is finite and nonempty, and `0` otherwise. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hypergraphSpectralRadius (k : ℕ) (H : Hypergraph V) : ℝ := by
  classical exact if h : V(H).Finite ∧ V(H).Nonempty then
    let _ : Fintype V(H) := h.1.fintype; (onVertexSubtype H).spectralRadius k else 0
lemma hypergraphSpectralRadius_def (k : ℕ) (H : Hypergraph V) :
    hypergraphSpectralRadius k H = by classical exact if h : V(H).Finite ∧ V(H).Nonempty then
      let _ : Fintype V(H) := h.1.fintype; (onVertexSubtype H).spectralRadius k else 0 := rfl

/-- Given `[Fintype V(H)]` and `[Nonempty V(H)]`, `hypergraphSpectralRadius k H` equals
`(onVertexSubtype H).spectralRadius k`. -/
theorem hypergraphSpectralRadius_eq_of_fintype (k : ℕ) (H : Hypergraph V)
    [inst : Fintype V(H)] [hne : Nonempty V(H)] :
    hypergraphSpectralRadius k H = (onVertexSubtype H).spectralRadius k := by
  classical rw [hypergraphSpectralRadius_def]; split_ifs with h
  · have hsub : h.1.fintype = inst := Subsingleton.elim _ _; rw [hsub]
  · exact (h ⟨Set.toFinite V(H), Set.nonempty_coe_sort.mp hne⟩).elim

/-- Unfolding of `hypergraphSpectralRadius k H` under `V(H).Finite` and `V(H).Nonempty`. -/
theorem hypergraphSpectralRadius_eq_of_finite_of_nonempty (k : ℕ) {H : Hypergraph V}
    (hfin : V(H).Finite) (hne : V(H).Nonempty) :
    hypergraphSpectralRadius k H =
      (let _ : Fintype V(H) := hfin.fintype; (onVertexSubtype H).spectralRadius k) := by
  let _ : Fintype V(H) := hfin.fintype; let _ : Nonempty V(H) := hne.to_subtype
  exact hypergraphSpectralRadius_eq_of_fintype k H

/-- When `V(H) = ∅`, `hypergraphSpectralRadius k H = 0`. -/
@[simp, grind =] theorem hypergraphSpectralRadius_eq_zero_of_vertexSet_empty (k : ℕ)
    {H : Hypergraph V} (hV : V(H) = ∅) : hypergraphSpectralRadius k H = 0 := by
  classical rw [hypergraphSpectralRadius_def]; split_ifs with h
  · exact (h.2.ne_empty hV).elim
  · rfl
/-- When `V(H)` is infinite, `hypergraphSpectralRadius k H = 0`. -/
theorem hypergraphSpectralRadius_eq_zero_of_not_finite (k : ℕ) {H : Hypergraph V}
    (hinf : ¬ V(H).Finite) : hypergraphSpectralRadius k H = 0 := by
  classical rw [hypergraphSpectralRadius_def]; split_ifs with h
  · exact (hinf h.1).elim
  · rfl
/-- `hypergraphSpectralRadius k H` is always nonnegative. -/
theorem hypergraphSpectralRadius_nonneg (k : ℕ) (H : Hypergraph V) :
    0 ≤ hypergraphSpectralRadius k H := by
  classical rw [hypergraphSpectralRadius_def]; split_ifs with h
  · let _ : Fintype V(H) := h.1.fintype; exact (onVertexSubtype H).spectralRadius_nonneg k
  · exact le_rfl

private lemma contract_comp_equiv {k : ℕ} {V₁ V₂ R : Type*} [Fintype V₁] [Fintype V₂]
    [CommSemiring R] (e : V₁ ≃ V₂) {A₁ : Hypermatrix k V₁ R} {A₂ : Hypermatrix k V₂ R}
    (hA : ∀ m : Fin k → V₁, A₁ m = A₂ (e ∘ m)) (z : V₂ → R) (i : V₁) :
    Hypermatrix.contract A₁ (z ∘ e) i = Hypermatrix.contract A₂ z (e i) := by
  cases k with
  | zero => simp
  | succ r =>
    simp only [Hypermatrix.contract_apply_succ, Function.comp_apply]
    have hcons : ∀ m : Fin r → V₁, e ∘ Fin.cons i m = Fin.cons (e i) (e ∘ m) :=
      fun _ ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
    simp_rw [hA, hcons]
    exact Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin r)) e)
      (fun m' : Fin r → V₂ ↦ A₂ (Fin.cons (e i) m') * ∏ j : Fin r, z (m' j))

private lemma isEigenvalue_comp_equiv {k : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (f : W₁ ≃ W₂) {B₁ : Hypermatrix k W₁ ℂ} {B₂ : Hypermatrix k W₂ ℂ}
    (hB : ∀ m : Fin k → W₁, B₁ m = B₂ (f ∘ m)) {μ : ℂ}
    (hμ : Hypermatrix.IsEigenvalue B₂ μ) : Hypermatrix.IsEigenvalue B₁ μ := by
  obtain ⟨z, hz_ne, hz_eq⟩ := hμ
  refine ⟨z ∘ f, fun h0 ↦ hz_ne (funext fun w ↦ by simpa using congrFun h0 (f.symm w)),
    funext fun i ↦ ?_⟩
  rw [contract_comp_equiv f hB z i, congrFun hz_eq (f i)]; simp [Hypermatrix.powVec_apply]

private lemma spectralRadius_eq_of_equiv {k : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) {A₁ : Hypermatrix k V₁ ℝ} {A₂ : Hypermatrix k V₂ ℝ}
    (hA : ∀ m : Fin k → V₁, A₁ m = A₂ (e ∘ m)) : A₁.spectralRadius = A₂.spectralRadius := by
  have hAC : ∀ m : Fin k → V₁, Hypermatrix.toComplex A₁ m = Hypermatrix.toComplex A₂ (e ∘ m) :=
    fun m ↦ congrArg Complex.ofReal (hA m)
  have hiff : ∀ μ : ℂ, Hypermatrix.IsEigenvalue (R := ℂ) (Hypermatrix.toComplex A₁) μ ↔
      Hypermatrix.IsEigenvalue (R := ℂ) (Hypermatrix.toComplex A₂) μ := fun _ ↦
    ⟨isEigenvalue_comp_equiv e.symm (fun m' ↦ by
      have hm : e ∘ (e.symm ∘ m') = m' := funext fun j ↦ e.apply_symm_apply (m' j)
      rw [hAC (e.symm ∘ m'), hm]), isEigenvalue_comp_equiv e hAC⟩
  simp only [Hypermatrix.spectralRadius_def, hiff]

/-- An edgeless hypergraph (`E(H) = ∅`) has order-`k` spectral radius `0`. -/
@[simp] theorem hypergraphSpectralRadius_eq_zero_of_edgeSet_empty (k : ℕ) {H : Hypergraph V}
    (hE : E(H) = ∅) : hypergraphSpectralRadius k H = 0 := by
  classical rw [hypergraphSpectralRadius_def]; split_ifs with h
  · let _ : Fintype V(H) := h.1.fintype
    have hA0 : (onVertexSubtype H).adjTensor k = 0 := funext fun _ ↦ by
      simp [Hypergraph.adjTensor_apply, hE]
    rw [Hypergraph.spectralRadius_def, hA0]
    refine le_antisymm (Real.sSup_le ?_ le_rfl) (Hypermatrix.spectralRadius_nonneg 0)
    rintro _ ⟨μ, ⟨z, hz_ne, hz_eq⟩, rfl⟩
    have ⟨i, hi⟩ : ∃ i : V(H), z i ≠ 0 := by
      by_contra hall; push Not at hall; exact hz_ne (funext hall)
    have hi_eq := congrFun hz_eq i
    have hcz : Hypermatrix.toComplex (0 : Hypermatrix k V(H) ℝ) = 0 := funext fun _ ↦ by simp
    rw [hcz, Hypermatrix.contract_zero] at hi_eq
    have h0 : (0 : ℂ) = μ * z i ^ (k - 1) := by simpa [Hypermatrix.powVec_apply] using hi_eq
    rcases mul_eq_zero.mp h0.symm with rfl | hpow
    · simp
    · exact (pow_ne_zero (k - 1) hi hpow).elim
  · rfl

/-- Any finite `k`-uniform hypergraph (`2 ≤ k`) with at least one hyperedge has strictly positive
spectral radius `0 < hypergraphSpectralRadius k H`. -/
theorem hypergraphSpectralRadius_pos_of_edgeSet_nonempty {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hfin : V(H).Finite) (hU : H.IsUniform k) (hne : E(H).Nonempty) :
    0 < hypergraphSpectralRadius k H := by
  obtain ⟨e, he⟩ := hne; let _ : Fintype V(H) := hfin.fintype
  let _ : Nonempty V(H) :=
    ((hU.hasNonemptyEdges (by omega) e he).mono (H.subset_vertexSet_of_mem_edgeSet he)).to_subtype
  rw [hypergraphSpectralRadius_eq_of_fintype k H, Hypergraph.spectralRadius_def]
  have hU₀ : (onVertexSubtype H).IsUniform k := isUniform_onVertexSubtype_iff.mpr hU
  let u := Hypermatrix.uniformVec k V(H)
  have hu_pos : u ∈ Hypermatrix.posOrthant V(H) := Hypermatrix.uniformVec_mem_posOrthant
  have hs₀E : (Subtype.val ⁻¹' e : Set V(H)) ∈ E(onVertexSubtype H) :=
    (preimage_val_mem_onVertexSubtype_edgeSet_iff (H.subset_vertexSet_of_mem_edgeSet he)).mpr he
  have hf₀ : (Set.toFinite (Subtype.val ⁻¹' e : Set V(H))).toFinset ∈
      (onVertexSubtype H).edgeFinset := Hypergraph.mem_edgeFinset.mpr (by simpa using hs₀E)
  have heval_pos : 0 < Hypermatrix.eval ((onVertexSubtype H).adjTensor k) u := by
    rw [(onVertexSubtype H).eval_adjTensor (by omega) hU₀ u]
    exact mul_pos (Nat.cast_pos.mpr (by omega)) (lt_of_lt_of_le (Finset.prod_pos fun w _ ↦ hu_pos w)
      (Finset.single_le_sum (fun _ _ ↦ Finset.prod_nonneg fun w _ ↦ (hu_pos w).le) hf₀))
  exact heval_pos.trans_le (Hypermatrix.eval_le_spectralRadius hk
    ((onVertexSubtype H).isSymmetric_adjTensor k) ((onVertexSubtype H).isNonneg_adjTensor k)
    (Hypermatrix.uniformVec_mem_unitSphereNonneg (by omega)))

/-- On a nonempty finite type `V`, when `V(H) = Set.univ`, `hypergraphSpectralRadius k H` coincides
with `H.spectralRadius k`. -/
theorem hypergraphSpectralRadius_eq_spectralRadius_of_univ [Fintype V] [Nonempty V] (k : ℕ)
    {H : Hypergraph V} (hV : V(H) = Set.univ) :
    hypergraphSpectralRadius k H = H.spectralRadius k := by
  let _ : Fintype V(H) := (Set.toFinite V(H)).fintype
  let _ : Nonempty V(H) := (hV.symm ▸ Set.univ_nonempty).to_subtype
  rw [hypergraphSpectralRadius_eq_of_fintype k H, Hypergraph.spectralRadius_def,
    Hypergraph.spectralRadius_def]
  let eqv : V(H) ≃ V :=
    ⟨Subtype.val, fun v ↦ ⟨v, hV.symm ▸ Set.mem_univ v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine spectralRadius_eq_of_equiv eqv fun m ↦ ?_
  have hrange : Subtype.val '' Set.range m = Set.range (eqv ∘ m) := by rw [← Set.range_comp]; rfl
  classical simp [Hypergraph.adjTensor_apply, hrange]

/-- Isomorphic hypergraphs have identical order-`k` adjacency spectral radius. -/
theorem Iso.hypergraphSpectralRadius_eq {V₁ V₂ : Type*} (k : ℕ) {H₁ : Hypergraph V₁}
    {H₂ : Hypergraph V₂} (φ : H₁.Iso H₂) :
    hypergraphSpectralRadius k H₁ = hypergraphSpectralRadius k H₂ := by
  by_cases h₁ : V(H₁).Finite ∧ V(H₁).Nonempty
  · have hfin₂ : V(H₂).Finite :=
      Set.finite_coe_iff.mp ((Equiv.finite_iff φ.toEquiv).mp (Set.finite_coe_iff.mpr h₁.1))
    have hne₂ : V(H₂).Nonempty := Set.nonempty_coe_sort.mp
      ((Equiv.nonempty_congr φ.toEquiv).mp (Set.nonempty_coe_sort.mpr h₁.2))
    let _ : Fintype V(H₁) := h₁.1.fintype; let _ : Nonempty V(H₁) := h₁.2.to_subtype
    let _ : Fintype V(H₂) := hfin₂.fintype; let _ : Nonempty V(H₂) := hne₂.to_subtype
    rw [hypergraphSpectralRadius_eq_of_fintype k H₁, hypergraphSpectralRadius_eq_of_fintype k H₂,
      Hypergraph.spectralRadius_def, Hypergraph.spectralRadius_def]
    refine spectralRadius_eq_of_equiv φ.toEquiv fun m ↦ ?_
    have hsub : Subtype.val '' Set.range m ⊆ V(H₁) := by rintro _ ⟨x, -, rfl⟩; exact x.2
    have hmap : Hypergraph.mapSet φ.toEquiv (Subtype.val '' Set.range m) =
        Subtype.val '' Set.range (φ.toEquiv ∘ m) := by
      rw [Hypergraph.mapSet_def, Set.preimage_image_eq _ Subtype.val_injective, ← Set.range_comp]
    have hiff : Subtype.val '' Set.range m ∈ E(H₁) ↔
        Subtype.val '' Set.range (φ.toEquiv ∘ m) ∈ E(H₂) := by
      rw [← φ.mapSet_mem_edgeSet_iff hsub, hmap]
    classical simp [Hypergraph.adjTensor_apply, mem_onVertexSubtype_edgeSet_iff, hiff]
  · have h₂ : ¬ (V(H₂).Finite ∧ V(H₂).Nonempty) := fun ⟨hf₂, hn₂⟩ ↦ h₁
      ⟨Set.finite_coe_iff.mp ((Equiv.finite_iff φ.toEquiv).mpr (Set.finite_coe_iff.mpr hf₂)),
       Set.nonempty_coe_sort.mp ((Equiv.nonempty_congr φ.toEquiv).mpr
         (Set.nonempty_coe_sort.mpr hn₂))⟩
    classical rw [hypergraphSpectralRadius_def, hypergraphSpectralRadius_def]; split_ifs; rfl

/-- Every complex eigenvalue `μ` of `Hypermatrix.toComplex (adjHypermatrix k H)` (`1 ≤ k`, finite
`V(H)`) satisfies `‖μ‖ ≤ hypergraphSpectralRadius k H`. -/
theorem norm_le_hypergraphSpectralRadius_of_isEigenvalue {k : ℕ} (hk : 1 ≤ k) {H : Hypergraph V}
    (hfin : V(H).Finite) {μ : ℂ} (hμ : let _ : Fintype V(H) := hfin.fintype
      Hypermatrix.IsEigenvalue (R := ℂ) (Hypermatrix.toComplex (adjHypermatrix k H)) μ) :
    ‖μ‖ ≤ hypergraphSpectralRadius k H := by
  let _ : Fintype V(H) := hfin.fintype; rcases hμ with ⟨z, hz_ne, hz_eq⟩
  have ⟨v₀, _⟩ : ∃ v : V(H), z v ≠ 0 := by
    by_contra hall; push Not at hall; exact hz_ne (funext hall)
  let _ : Nonempty V(H) := ⟨v₀⟩
  rw [hypergraphSpectralRadius_eq_of_fintype k H, Hypergraph.spectralRadius_def,
    ← adjHypermatrix_def]
  exact Hypermatrix.norm_le_spectralRadius hk ⟨z, hz_ne, hz_eq⟩

/-- For `2 ≤ k` and finite nonempty `V(H)`, `hypergraphSpectralRadius k H` is a real eigenvalue of
`adjHypermatrix k H`. -/
theorem isEigenvalue_hypergraphSpectralRadius {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hfin : V(H).Finite) (hne : V(H).Nonempty) :
    let _ : Fintype V(H) := hfin.fintype
    (adjHypermatrix k H).IsEigenvalue (hypergraphSpectralRadius k H) := by
  let _ : Fintype V(H) := hfin.fintype; let _ : Nonempty V(H) := hne.to_subtype
  rw [hypergraphSpectralRadius_eq_of_fintype k H, Hypergraph.spectralRadius_def,
    ← adjHypermatrix_def]
  exact Hypermatrix.isEigenvalue_spectralRadius hk (isSymmetric_adjHypermatrix k H)
    (isNonneg_adjHypermatrix k H)

/-- For `2 ≤ k` and finite nonempty `V(H)`, `hypergraphSpectralRadius k H` is the maximum modulus
among all complex eigenvalues of `Hypermatrix.toComplex (adjHypermatrix k H)`. -/
theorem isGreatest_norm_eigenvalues_hypergraphSpectralRadius {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hfin : V(H).Finite) (hne : V(H).Nonempty) :
    let _ : Fintype V(H) := hfin.fintype
    IsGreatest { t : ℝ | ∃ μ : ℂ,
      Hypermatrix.IsEigenvalue (R := ℂ) (Hypermatrix.toComplex (adjHypermatrix k H)) μ ∧ t = ‖μ‖ }
      (hypergraphSpectralRadius k H) := by
  let _ : Fintype V(H) := hfin.fintype; let _ : Nonempty V(H) := hne.to_subtype
  rw [hypergraphSpectralRadius_eq_of_fintype k H, Hypergraph.spectralRadius_def,
    ← adjHypermatrix_def]
  exact Hypermatrix.isGreatest_norm_eigenvalues_spectralRadius hk
    (isSymmetric_adjHypermatrix k H) (isNonneg_adjHypermatrix k H)
end VertexSubtypeAndSpectralRadius

/-! ### Section 2: Subhypergraph monotonicity and strict inequality for connected `k`-graphs -/

section SubhypergraphMonotonicity

variable {V : Type*}

/-- On a nonempty vertex set `V(H)`, `adjHypermatrix k H` of a `k`-uniform hypergraph (`2 ≤ k`) is
weakly irreducible if and only if `H` is connected. -/
theorem isWeaklyIrreducible_adjHypermatrix_iff_isConnected {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hne : V(H).Nonempty) (hU : H.IsUniform k) :
    (adjHypermatrix k H).IsWeaklyIrreducible ↔ H.IsConnected := by
  let _ : Nonempty V(H) := hne.to_subtype
  rw [adjHypermatrix_def, Hypermatrix.isWeaklyIrreducible_iff_of_pos (by omega),
    ← isConnected_onVertexSubtype_iff,
    (onVertexSubtype H).isConnected_iff_forall_cut_adjTensor_pos hk rfl
      (isUniform_onVertexSubtype_iff.mpr hU)]

private def subVertexEmb {G H : Hypergraph V} (hsub : V(G) ⊆ V(H)) : V(G) ↪ V(H) :=
  ⟨fun w ↦ ⟨w.1, hsub w.2⟩,
   fun a b (h : (⟨a.1, _⟩ : V(H)) = ⟨b.1, _⟩) ↦ Subtype.ext (congrArg (Subtype.val : V(H) → V) h)⟩
@[simp] private lemma subVertexEmb_coe {G H : Hypergraph V} (hsub : V(G) ⊆ V(H)) (w : V(G)) :
    ((subVertexEmb hsub w : V(H)) : V) = (w : V) := rfl
private def subTupleEmb (k : ℕ) {G H : Hypergraph V} (hsub : V(G) ⊆ V(H)) :
    (Fin k → V(G)) ↪ (Fin k → V(H)) :=
  ⟨fun m ↦ subVertexEmb hsub ∘ m,
   fun _ _ h ↦ funext fun j ↦ (subVertexEmb hsub).injective (congrFun h j)⟩
@[simp] private lemma subTupleEmb_apply {k : ℕ} {G H : Hypergraph V} (hsub : V(G) ⊆ V(H))
    (m : Fin k → V(G)) (j : Fin k) : subTupleEmb k hsub m j = subVertexEmb hsub (m j) := rfl
private lemma range_subTupleEmb {k : ℕ} {G H : Hypergraph V} (hsub : V(G) ⊆ V(H))
    (m : Fin k → V(G)) :
    Subtype.val '' Set.range (subTupleEmb k hsub m) = Subtype.val '' Set.range m := by ext v; simp

private noncomputable def extendVecZero {G H : Hypergraph V} (x : V(G) → ℝ) : V(H) → ℝ :=
  fun u ↦ by classical exact if hu : u.1 ∈ V(G) then x ⟨u.1, hu⟩ else 0
private lemma extendVecZero_apply_of_mem {G H : Hypergraph V} (x : V(G) → ℝ) {u : V(H)}
    (hu : u.1 ∈ V(G)) : extendVecZero (H := H) x u = x ⟨u.1, hu⟩ := by
  classical simp [extendVecZero, hu]
private lemma extendVecZero_apply_of_notMem {G H : Hypergraph V} (x : V(G) → ℝ) {u : V(H)}
    (hu : u.1 ∉ V(G)) : extendVecZero (H := H) x u = 0 := by
  classical simp [extendVecZero, hu]
private lemma extendVecZero_subVertexEmb {G H : Hypergraph V} (hsub : V(G) ⊆ V(H))
    (x : V(G) → ℝ) (w : V(G)) : extendVecZero (H := H) x (subVertexEmb hsub w) = x w :=
  extendVecZero_apply_of_mem x w.2

private lemma extendVecZero_mem_unitSphereNonneg {k : ℕ} (hk : 1 ≤ k) {G H : Hypergraph V}
    [Fintype V(G)] [Fintype V(H)] (hsub : V(G) ⊆ V(H)) {x : V(G) → ℝ}
    (hx : x ∈ Hypermatrix.unitSphereNonneg k V(G)) :
    extendVecZero (H := H) x ∈ Hypermatrix.unitSphereNonneg k V(H) := by
  classical refine ⟨fun u ↦ ?_, ?_⟩
  · by_cases hu : u.1 ∈ V(G)
    · rw [extendVecZero_apply_of_mem x hu]; exact hx.1 _
    · rw [extendVecZero_apply_of_notMem x hu]
  · have hmap : ∑ u ∈ Finset.univ.map (subVertexEmb hsub), extendVecZero (H := H) x u ^ k =
        ∑ w : V(G), x w ^ k := by
      rw [Finset.sum_map]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [extendVecZero_subVertexEmb]
    rw [← hx.2, ← hmap]
    refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_).symm
    have hnot : u.1 ∉ V(G) := fun huG ↦
      hu (Finset.mem_map.mpr ⟨⟨u.1, huG⟩, Finset.mem_univ _, rfl⟩)
    rw [extendVecZero_apply_of_notMem x hnot, zero_pow (by omega)]

private lemma sum_subTupleEmb_le_eval {k : ℕ} {G H : Hypergraph V} [Fintype V(G)] [Fintype V(H)]
    (hsub : V(G) ⊆ V(H)) {y : V(H) → ℝ} (hy : y ∈ Hypermatrix.nonnegOrthant V(H)) :
    (∑ m : Fin k → V(G), adjHypermatrix k H (subTupleEmb k hsub m) *
        ∏ j : Fin k, y (subTupleEmb k hsub m j)) ≤ Hypermatrix.eval (adjHypermatrix k H) y := by
  let F : (Fin k → V(H)) → ℝ := fun m' ↦ adjHypermatrix k H m' * ∏ j : Fin k, y (m' j)
  change (∑ m : Fin k → V(G), F (subTupleEmb k hsub m)) ≤ Hypermatrix.eval (adjHypermatrix k H) y
  rw [Hypermatrix.eval_def, ← Finset.sum_map Finset.univ (subTupleEmb k hsub)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m' _ _ ↦
    mul_nonneg (isNonneg_adjHypermatrix k H m') (Finset.prod_nonneg fun j _ ↦ hy (m' j))

private lemma adjHypermatrix_le_subTupleEmb {k : ℕ} {G H : Hypergraph V}
    (hsub : G.IsSubhypergraph H) (m : Fin k → V(G)) :
    adjHypermatrix k G m ≤ adjHypermatrix k H (subTupleEmb k hsub.1 m) := by
  classical rw [adjHypermatrix_apply, adjHypermatrix_apply, range_subTupleEmb]
  split_ifs with hEG hEH
  · exact le_rfl
  · exact (hEH (hsub.2 hEG)).elim
  · positivity
  · exact le_rfl

private lemma eval_le_eval_extendVecZero (k : ℕ) {G H : Hypergraph V} [Fintype V(G)]
    [Fintype V(H)] (hsub : G.IsSubhypergraph H) {x : V(G) → ℝ}
    (hx : x ∈ Hypermatrix.nonnegOrthant V(G)) :
    Hypermatrix.eval (adjHypermatrix k G) x ≤
      Hypermatrix.eval (adjHypermatrix k H) (extendVecZero (H := H) x) := by
  have hx' : extendVecZero (H := H) x ∈ Hypermatrix.nonnegOrthant V(H) := fun u ↦ by
    by_cases hu : u.1 ∈ V(G)
    · rw [extendVecZero_apply_of_mem x hu]; exact hx _
    · rw [extendVecZero_apply_of_notMem x hu]
  refine (?_ : Hypermatrix.eval (adjHypermatrix k G) x ≤
    ∑ m : Fin k → V(G), adjHypermatrix k H (subTupleEmb k hsub.1 m) *
      ∏ j : Fin k, extendVecZero (H := H) x (subTupleEmb k hsub.1 m j)).trans
    (sum_subTupleEmb_le_eval hsub.1 hx')
  rw [Hypermatrix.eval_def]; refine Finset.sum_le_sum fun m _ ↦ ?_
  have hprod : (∏ j : Fin k, x (m j)) =
      ∏ j : Fin k, extendVecZero (H := H) x (subTupleEmb k hsub.1 m j) :=
    Finset.prod_congr rfl fun j _ ↦ (extendVecZero_subVertexEmb hsub.1 x (m j)).symm
  rw [hprod]
  exact mul_le_mul_of_nonneg_right (adjHypermatrix_le_subTupleEmb hsub m)
    (Finset.prod_nonneg fun _ _ ↦ hx' _)

/-- **Subhypergraph monotonicity of spectral radius**: if `2 ≤ k`, `V(H)` is finite, and `G` is a
subhypergraph of `H`, then `hypergraphSpectralRadius k G ≤ hypergraphSpectralRadius k H`. -/
theorem hypergraphSpectralRadius_mono {k : ℕ} (hk : 2 ≤ k) {G H : Hypergraph V}
    (hfin : V(H).Finite) (hsub : G.IsSubhypergraph H) :
    hypergraphSpectralRadius k G ≤ hypergraphSpectralRadius k H := by
  by_cases hneG : V(G).Nonempty
  · let _ : Fintype V(G) := (hfin.subset hsub.1).fintype; let _ : Nonempty V(G) := hneG.to_subtype
    let _ : Fintype V(H) := hfin.fintype; let _ : Nonempty V(H) := (hneG.mono hsub.1).to_subtype
    rw [hypergraphSpectralRadius_eq_of_fintype k G, hypergraphSpectralRadius_eq_of_fintype k H,
      Hypergraph.spectralRadius_def, Hypergraph.spectralRadius_def, ← adjHypermatrix_def,
      ← adjHypermatrix_def, Hypermatrix.spectralRadius_eq_eval_principalEigenvector hk
      (isSymmetric_adjHypermatrix k G) (isNonneg_adjHypermatrix k G)]
    have hx_sph := Hypermatrix.principalEigenvector_mem_unitSphereNonneg hk (adjHypermatrix k G)
    exact (eval_le_eval_extendVecZero k hsub hx_sph.1).trans
      (Hypermatrix.eval_le_spectralRadius hk (isSymmetric_adjHypermatrix k H)
        (isNonneg_adjHypermatrix k H) (extendVecZero_mem_unitSphereNonneg (by omega) hsub.1 hx_sph))
  · rw [hypergraphSpectralRadius_eq_zero_of_vertexSet_empty k
      (Set.not_nonempty_iff_eq_empty.mp hneG)]
    exact hypergraphSpectralRadius_nonneg k H

/-- **Strict subhypergraph spectral radius inequality for connected `k`-graphs**: if `2 ≤ k`, `H`
is a finite connected `k`-uniform hypergraph with `E(H).Nonempty`, and `G` is a proper
subhypergraph of `H` (`G ≠ H`), then
`hypergraphSpectralRadius k G < hypergraphSpectralRadius k H`. -/
theorem hypergraphSpectralRadius_lt_of_isSubhypergraph_ne {k : ℕ} (hk : 2 ≤ k)
    {G H : Hypergraph V} (hfin : V(H).Finite) (hU : H.IsUniform k) (hConn : H.IsConnected)
    (hne : E(H).Nonempty) (hsub : G.IsSubhypergraph H) (hneGH : G ≠ H) :
    hypergraphSpectralRadius k G < hypergraphSpectralRadius k H := by
  refine lt_of_le_of_ne (hypergraphSpectralRadius_mono hk hfin hsub) fun heq ↦ ?_
  by_cases hneG : V(G).Nonempty
  · let _ : Fintype V(G) := (hfin.subset hsub.1).fintype; let _ : Nonempty V(G) := hneG.to_subtype
    let _ : Fintype V(H) := hfin.fintype; let _ : Nonempty V(H) := hConn.1.to_subtype
    rw [hypergraphSpectralRadius_eq_of_fintype k G, hypergraphSpectralRadius_eq_of_fintype k H,
      Hypergraph.spectralRadius_def, Hypergraph.spectralRadius_def, ← adjHypermatrix_def,
      ← adjHypermatrix_def] at heq
    let x := Hypermatrix.principalEigenvector hk (adjHypermatrix k G)
    have hx_sph := Hypermatrix.principalEigenvector_mem_unitSphereNonneg hk (adjHypermatrix k G)
    let x' := extendVecZero (H := H) x
    have hx'_sph := extendVecZero_mem_unitSphereNonneg (by omega) hsub.1 hx_sph
    have hevalG : (adjHypermatrix k G).spectralRadius = Hypermatrix.eval (adjHypermatrix k G) x :=
      Hypermatrix.spectralRadius_eq_eval_principalEigenvector hk
        (isSymmetric_adjHypermatrix k G) (isNonneg_adjHypermatrix k G)
    have heval_eq : Hypermatrix.eval (adjHypermatrix k H) x' =
        (adjHypermatrix k H).spectralRadius :=
      le_antisymm (Hypermatrix.eval_le_spectralRadius hk (isSymmetric_adjHypermatrix k H)
        (isNonneg_adjHypermatrix k H) hx'_sph)
        (by linarith [hevalG, heq, eval_le_eval_extendVecZero k hsub hx_sph.1])
    have hx'_max : IsMaxOn (Hypermatrix.eval (adjHypermatrix k H))
        (Hypermatrix.unitSphereNonneg k V(H)) x' :=
      (Hypermatrix.isMaxOn_unitSphereNonneg_iff_isEigenvector hk
        (isSymmetric_adjHypermatrix k H) (isNonneg_adjHypermatrix k H) hx'_sph).mpr
        ((Hypermatrix.eval_eq_spectralRadius_iff_isEigenvector hk
          (isSymmetric_adjHypermatrix k H) (isNonneg_adjHypermatrix k H) hx'_sph).mp heval_eq)
    have hx'_pos : x' ∈ Hypermatrix.posOrthant V(H) :=
      Hypermatrix.mem_posOrthant_of_isMaxOn_unitSphereNonneg hk (isNonneg_adjHypermatrix k H)
        ((isWeaklyIrreducible_adjHypermatrix_iff_isConnected hk hConn.1 hU).mpr hConn)
        hx'_sph hx'_max
    have hVG_eq : V(G) = V(H) := Set.Subset.antisymm hsub.1 fun v hvH ↦ by
      by_contra hvG
      linarith [hx'_pos ⟨v, hvH⟩, extendVecZero_apply_of_notMem x (u := ⟨v, hvH⟩) hvG]
    have ⟨e, heH, heG⟩ : ∃ e ∈ E(H), e ∉ E(G) := by
      by_contra hall; push Not at hall
      exact hneGH (Hypergraph.ext hVG_eq (Set.Subset.antisymm hsub.2 hall))
    classical let _ : Fintype e := (hU.finite_of_mem heH).fintype
    have hcard_e : Fintype.card e = k := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hU.ncard_eq heH
    let eqv : Fin k ≃ e := (Fintype.equivFinOfCardEq hcard_e).symm
    let m₀ : Fin k → V(G) := fun j ↦
      ⟨(eqv j : V), by rw [hVG_eq]; exact H.mem_vertexSet_of_mem_edgeSet heH (eqv j).2⟩
    have hrange_m₀ : Subtype.val '' Set.range m₀ = e := by
      ext v; simp only [Set.mem_image, Set.mem_range]
      refine ⟨?_, fun hv ↦ ⟨⟨v, by rw [hVG_eq]; exact H.mem_vertexSet_of_mem_edgeSet heH hv⟩,
        ⟨eqv.symm ⟨v, hv⟩, Subtype.ext (by simp [m₀])⟩, rfl⟩⟩
      rintro ⟨w, ⟨j, hj⟩, rfl⟩; rw [congrArg Subtype.val hj.symm]; exact (eqv j).2
    have hlt_sum : Hypermatrix.eval (adjHypermatrix k G) x <
        ∑ m : Fin k → V(G), adjHypermatrix k H (subTupleEmb k hsub.1 m) *
          ∏ j : Fin k, x' (subTupleEmb k hsub.1 m j) := by
      rw [Hypermatrix.eval_def]
      refine Finset.sum_lt_sum (fun m _ ↦ ?_) ⟨m₀, Finset.mem_univ m₀, ?_⟩
      · rw [Finset.prod_congr rfl fun j _ ↦ (extendVecZero_subVertexEmb hsub.1 x (m j)).symm]
        exact mul_le_mul_of_nonneg_right (adjHypermatrix_le_subTupleEmb hsub m)
          (Finset.prod_nonneg fun _ _ ↦ (hx'_pos _).le)
      · have hG0 : adjHypermatrix k G m₀ = 0 := by simp [adjHypermatrix_apply, hrange_m₀, heG]
        have hH_pos : 0 < adjHypermatrix k H (subTupleEmb k hsub.1 m₀) := by
          rw [adjHypermatrix_apply, range_subTupleEmb, hrange_m₀, ite_eq_left heH]; positivity
        rw [hG0, zero_mul]; exact mul_pos hH_pos (Finset.prod_pos fun _ _ ↦ hx'_pos _)
    linarith [hlt_sum.trans_le (sum_subTupleEmb_le_eval hsub.1 fun u ↦ (hx'_pos u).le),
      hevalG, heq, heval_eq]
  · rw [hypergraphSpectralRadius_eq_zero_of_vertexSet_empty k
      (Set.not_nonempty_iff_eq_empty.mp hneG)] at heq
    linarith [hypergraphSpectralRadius_pos_of_edgeSet_nonempty hk hfin hU hne]
end SubhypergraphMonotonicity

/-! ### Section 3: Perron vectors of connected uniform hypergraphs -/

section PerronVector
variable {V : Type*}

/-- A vector `x : V → ℝ` is a *Perron vector* of order `k` on `H` if `V(H)` is finite and nonempty,
`x` is strictly positive on `V(H)`, and its restriction to `V(H)` is an eigenvector of
`adjHypermatrix k H` associated with `hypergraphSpectralRadius k H`. -/
@[expose, nolint defsWithUnderscore]
def IsPerronVector (k : ℕ) (H : Hypergraph V) (x : V → ℝ) : Prop :=
  ∃ (hfin : V(H).Finite), V(H).Nonempty ∧ (∀ v ∈ V(H), 0 < x v) ∧
    (let _ : Fintype V(H) := hfin.fintype
     (adjHypermatrix k H).IsEigenvector (hypergraphSpectralRadius k H) (fun v : V(H) ↦ x v.1))
lemma isPerronVector_def (k : ℕ) (H : Hypergraph V) (x : V → ℝ) :
    IsPerronVector k H x ↔ ∃ (hfin : V(H).Finite), V(H).Nonempty ∧ (∀ v ∈ V(H), 0 < x v) ∧
      (let _ : Fintype V(H) := hfin.fintype
       (adjHypermatrix k H).IsEigenvector (hypergraphSpectralRadius k H)
         (fun v : V(H) ↦ x v.1)) := Iff.rfl
@[simp, grind =] theorem isPerronVector_iff (k : ℕ) (H : Hypergraph V) (x : V → ℝ) :
    IsPerronVector k H x ↔ ∃ (hfin : V(H).Finite), V(H).Nonempty ∧ (∀ v ∈ V(H), 0 < x v) ∧
      (let _ : Fintype V(H) := hfin.fintype
       (adjHypermatrix k H).IsEigenvector (hypergraphSpectralRadius k H)
         (fun v : V(H) ↦ x v.1)) := Iff.rfl

/-- Characterization of `IsPerronVector k H x` under any `[Fintype V(H)]` instance. -/
private lemma isPerronVector_iff_of_fintype {k : ℕ} {H : Hypergraph V} [inst : Fintype V(H)]
    {x : V → ℝ} : IsPerronVector k H x ↔ V(H).Nonempty ∧ (∀ v ∈ V(H), 0 < x v) ∧
      (adjHypermatrix k H).IsEigenvector (hypergraphSpectralRadius k H)
        (fun v : V(H) ↦ x v.1) := by
  rw [isPerronVector_iff]
  refine ⟨fun ⟨hfin, hne, hpos, heig⟩ ↦ ?_, fun ⟨hne, hpos, heig⟩ ↦ ?_⟩
  · have hsub : hfin.fintype = inst := Subsingleton.elim _ _; exact ⟨hne, hpos, hsub ▸ heig⟩
  · have hfin : V(H).Finite := Set.toFinite V(H)
    have hsub : hfin.fintype = inst := Subsingleton.elim _ _
    exact ⟨hfin, hne, hpos, hsub.symm ▸ heig⟩

/-- Every Perron vector of `H` witnesses finiteness of `V(H)`. -/
theorem IsPerronVector.finite_vertexSet {k : ℕ} {H : Hypergraph V} {x : V → ℝ}
    (hx : IsPerronVector k H x) : V(H).Finite := hx.choose
/-- Every Perron vector of `H` witnesses nonemptiness of `V(H)`. -/
theorem IsPerronVector.vertexSet_nonempty {k : ℕ} {H : Hypergraph V} {x : V → ℝ}
    (hx : IsPerronVector k H x) : V(H).Nonempty := hx.choose_spec.1
/-- Every Perron vector of `H` is strictly positive on `V(H)`. -/
theorem IsPerronVector.pos {k : ℕ} {H : Hypergraph V} {x : V → ℝ}
    (hx : IsPerronVector k H x) {v : V} (hv : v ∈ V(H)) : 0 < x v := hx.choose_spec.2.1 v hv

/-- **Existence of a Perron vector**: every finite connected `k`-uniform hypergraph (`2 ≤ k`)
admits a Perron vector `x : V → ℝ`. -/
theorem exists_isPerronVector {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V} (hfin : V(H).Finite)
    (hU : H.IsUniform k) (hConn : H.IsConnected) : ∃ x : V → ℝ, IsPerronVector k H x := by
  classical
  let _ : Fintype V(H) := hfin.fintype; let _ : Nonempty V(H) := hConn.1.to_subtype
  let p : V(H) → ℝ := Hypermatrix.principalEigenvector hk (adjHypermatrix k H)
  have hp_pos : p ∈ Hypermatrix.posOrthant V(H) :=
    Hypermatrix.principalEigenvector_mem_posOrthant hk (isNonneg_adjHypermatrix k H)
      ((isWeaklyIrreducible_adjHypermatrix_iff_isConnected hk hConn.1 hU).mpr hConn)
  have hp_eig : (adjHypermatrix k H).IsEigenvector (hypergraphSpectralRadius k H) p := by
    rw [hypergraphSpectralRadius_eq_of_fintype k H, Hypergraph.spectralRadius_def,
      ← adjHypermatrix_def]
    exact Hypermatrix.isEigenvector_principalEigenvector hk
      (isSymmetric_adjHypermatrix k H) (isNonneg_adjHypermatrix k H)
  let x : V → ℝ := fun v ↦ if hv : v ∈ V(H) then p ⟨v, hv⟩ else 1
  refine ⟨x, isPerronVector_iff_of_fintype.mpr ⟨hConn.1, fun v hv ↦ ?_, ?_⟩⟩
  · simp [x, hv, hp_pos ⟨v, hv⟩]
  · have hx_eq : (fun u : V(H) ↦ x u.1) = p := funext fun u ↦ by simp [x, u.2]
    rwa [hx_eq]

/-- **Explicit combinatorial eigen-equation for a Perron vector**: for `1 ≤ k`, `H.IsUniform k`, a
Perron vector `x` of `H`, and `v ∈ V(H)`, the sum over `e ∈ H.incEdges v` of `∏ᶠ w ∈ e \ {v}, x w`
equals `hypergraphSpectralRadius k H * x v ^ (k - 1)`. -/
theorem IsPerronVector.contract_eq {k : ℕ} (hk : 1 ≤ k) {H : Hypergraph V} (hU : H.IsUniform k)
    {x : V → ℝ} (hx : IsPerronVector k H x) {v : V} (hv : v ∈ V(H)) :
    (∑ᶠ e ∈ H.incEdges v, ∏ᶠ w ∈ e \ {v}, x w) =
      hypergraphSpectralRadius k H * x v ^ (k - 1) := by
  classical
  have hfin := hx.finite_vertexSet; let _ : Fintype V(H) := hfin.fintype
  rcases isPerronVector_iff_of_fintype.mp hx with ⟨-, -, heig⟩
  have hU₀ : (onVertexSubtype H).IsUniform k := isUniform_onVertexSubtype_iff.mpr hU
  let v₀ : V(H) := ⟨v, hv⟩
  have hcoord := congrFun heig.2 v₀
  simp only [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] at hcoord
  rw [← hcoord, adjHypermatrix_def, (onVertexSubtype H).contract_adjTensor_apply hk hU₀,
    finsum_mem_eq_finite_toFinset_sum _ (H.finite_incEdges hfin v)]; symm
  refine Finset.sum_bij (fun (s : Finset V(H)) _ ↦ Subtype.val '' (s : Set V(H)))
    (fun s hs ↦ (Set.Finite.mem_toFinset _).mpr ?_)
    (fun _ _ _ _ h ↦ Finset.coe_injective (Set.image_injective.mpr Subtype.val_injective h))
    (fun e he ↦ ?_) (fun s _ ↦ ?_)
  · rcases Hypergraph.mem_incEdgeFinset.mp hs with ⟨hsE, hsv⟩
    exact Hypergraph.mem_incEdges_iff.mpr ⟨mem_onVertexSubtype_edgeSet_iff.mp hsE, ⟨v₀, hsv, rfl⟩⟩
  · rcases Hypergraph.mem_incEdges_iff.mp ((Set.Finite.mem_toFinset _).mp he) with ⟨heE, hve⟩
    have hscoe := image_val_subsetToFinset (H.subset_vertexSet_of_mem_edgeSet heE)
    refine ⟨subsetToFinset e, Hypergraph.mem_incEdgeFinset.mpr
      ⟨?_, mem_subsetToFinset_iff.mpr hve⟩, hscoe⟩
    rw [mem_onVertexSubtype_edgeSet_iff, hscoe]; exact heE
  · have hfin_diff : (Subtype.val '' (s : Set V(H)) \ {v}).Finite :=
      (s.finite_toSet.image Subtype.val).subset Set.sdiff_subset
    rw [finprod_mem_eq_finite_toFinset_prod _ hfin_diff]
    let dEq : DecidableEq V(H) := Classical.decEq V(H)
    refine Finset.prod_bij (fun (u : V(H)) _ ↦ u.1)
      (fun u hu ↦ (Set.Finite.mem_toFinset _).mpr ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
    · rcases (@Finset.mem_erase V(H) dEq u v₀ s).mp hu with ⟨huv, hus⟩
      exact ⟨⟨u, hus, rfl⟩, fun h ↦ huv (Subtype.ext (Set.mem_singleton_iff.mp h))⟩
    · rcases (Set.Finite.mem_toFinset _).mp hw with ⟨⟨u, hus, rfl⟩, hne⟩
      exact ⟨u, (@Finset.mem_erase V(H) dEq u v₀ s).mpr
        ⟨fun h ↦ hne (Set.mem_singleton_iff.mpr (congrArg Subtype.val h)), hus⟩, rfl⟩

/-- **Uniqueness of the Perron vector up to positive scaling**: on a connected `k`-uniform
hypergraph (`2 ≤ k`), any two Perron vectors `x` and `y` satisfy `x v = c * y v` for all
`v ∈ V(H)` for some scalar `c > 0`. -/
theorem IsPerronVector.unique_up_to_pos_smul {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hU : H.IsUniform k) (hConn : H.IsConnected) {x y : V → ℝ}
    (hx : IsPerronVector k H x) (hy : IsPerronVector k H y) :
    ∃ c : ℝ, 0 < c ∧ ∀ v ∈ V(H), x v = c * y v := by
  let _ : Fintype V(H) := hx.finite_vertexSet.fintype
  rcases isPerronVector_iff_of_fintype.mp hx with ⟨hne, hx_pos, hx_eig⟩
  rcases isPerronVector_iff_of_fintype.mp hy with ⟨-, hy_pos, hy_eig⟩
  obtain ⟨c, hc_pos, hxy⟩ :=
    Hypermatrix.exists_pos_smul_eq_of_isEigenvector_of_mem_posOrthant hk
      (isNonneg_adjHypermatrix k H)
      ((isWeaklyIrreducible_adjHypermatrix_iff_isConnected hk hne hU).mpr hConn)
      (fun u ↦ hx_pos u.1 u.2) (fun u ↦ hy_pos u.1 u.2) hx_eig hy_eig
  exact ⟨c, hc_pos, fun v hv ↦ congrFun hxy ⟨v, hv⟩⟩

end PerronVector

/-! ### Section 4: Li–Shao–Qi edge-moving operation and strict spectral radius theorem -/

section EdgeMove

variable {V : Type*}

/-- `IsEdgeMove H u e v H'` states that `H'` is obtained from `H` without creating multiple
hyperedges by moving `r` distinct hyperedges `e 0, …, e (r - 1) ∈ E(H)` (none containing
`u ∈ V(H)`) from vertices `v i ∈ e i` to `u`, replacing each `e i` with `(e i \ {v i}) ∪ {u}`. -/
@[expose, nolint defsWithUnderscore]
def IsEdgeMove (H : Hypergraph V) (u : V) {r : ℕ} (e : Fin r → Set V) (v : Fin r → V)
    (H' : Hypergraph V) : Prop :=
  u ∈ V(H) ∧ Function.Injective e ∧ (∀ i, e i ∈ E(H) ∧ u ∉ e i ∧ v i ∈ e i) ∧
    Function.Injective (fun i ↦ (e i \ {v i}) ∪ {u}) ∧
    (∀ i, (e i \ {v i}) ∪ {u} ∉ E(H) \ Set.range e) ∧
    V(H') = V(H) ∧ E(H') = (E(H) \ Set.range e) ∪ Set.range (fun i ↦ (e i \ {v i}) ∪ {u})
lemma isEdgeMove_def (H : Hypergraph V) (u : V) {r : ℕ} (e : Fin r → Set V) (v : Fin r → V)
    (H' : Hypergraph V) : IsEdgeMove H u e v H' ↔
      u ∈ V(H) ∧ Function.Injective e ∧ (∀ i, e i ∈ E(H) ∧ u ∉ e i ∧ v i ∈ e i) ∧
        Function.Injective (fun i ↦ (e i \ {v i}) ∪ {u}) ∧
        (∀ i, (e i \ {v i}) ∪ {u} ∉ E(H) \ Set.range e) ∧ V(H') = V(H) ∧
        E(H') = (E(H) \ Set.range e) ∪ Set.range (fun i ↦ (e i \ {v i}) ∪ {u}) := Iff.rfl
@[simp, grind =] theorem isEdgeMove_iff (H : Hypergraph V) (u : V) {r : ℕ} (e : Fin r → Set V)
    (v : Fin r → V) (H' : Hypergraph V) : IsEdgeMove H u e v H' ↔
      u ∈ V(H) ∧ Function.Injective e ∧ (∀ i, e i ∈ E(H) ∧ u ∉ e i ∧ v i ∈ e i) ∧
        Function.Injective (fun i ↦ (e i \ {v i}) ∪ {u}) ∧
        (∀ i, (e i \ {v i}) ∪ {u} ∉ E(H) \ Set.range e) ∧ V(H') = V(H) ∧
        E(H') = (E(H) \ Set.range e) ∪ Set.range (fun i ↦ (e i \ {v i}) ∪ {u}) := Iff.rfl

namespace IsEdgeMove
theorem mem_vertexSet {H H' : Hypergraph V} {u : V} {r : ℕ} {e : Fin r → Set V} {v : Fin r → V}
    (h : IsEdgeMove H u e v H') : u ∈ V(H) := h.1
theorem injective_edge {H H' : Hypergraph V} {u : V} {r : ℕ} {e : Fin r → Set V} {v : Fin r → V}
    (h : IsEdgeMove H u e v H') : Function.Injective e := h.2.1
theorem edge_mem {H H' : Hypergraph V} {u : V} {r : ℕ} {e : Fin r → Set V} {v : Fin r → V}
    (h : IsEdgeMove H u e v H') (i : Fin r) : e i ∈ E(H) := (h.2.2.1 i).1
theorem notMem_edge {H H' : Hypergraph V} {u : V} {r : ℕ} {e : Fin r → Set V} {v : Fin r → V}
    (h : IsEdgeMove H u e v H') (i : Fin r) : u ∉ e i := (h.2.2.1 i).2.1
theorem mem_edge {H H' : Hypergraph V} {u : V} {r : ℕ} {e : Fin r → Set V} {v : Fin r → V}
    (h : IsEdgeMove H u e v H') (i : Fin r) : v i ∈ e i := (h.2.2.1 i).2.2
theorem injective_movedEdge {H H' : Hypergraph V} {u : V} {r : ℕ} {e : Fin r → Set V}
    {v : Fin r → V} (h : IsEdgeMove H u e v H') :
    Function.Injective (fun i ↦ (e i \ {v i}) ∪ {u}) := h.2.2.2.1
theorem movedEdge_notMem_diff {H H' : Hypergraph V} {u : V} {r : ℕ} {e : Fin r → Set V}
    {v : Fin r → V} (h : IsEdgeMove H u e v H') (i : Fin r) :
    (e i \ {v i}) ∪ {u} ∉ E(H) \ Set.range e := h.2.2.2.2.1 i
theorem vertexSet_eq {H H' : Hypergraph V} {u : V} {r : ℕ} {e : Fin r → Set V} {v : Fin r → V}
    (h : IsEdgeMove H u e v H') : V(H') = V(H) := h.2.2.2.2.2.1
theorem edgeSet_eq {H H' : Hypergraph V} {u : V} {r : ℕ} {e : Fin r → Set V} {v : Fin r → V}
    (h : IsEdgeMove H u e v H') :
    E(H') = (E(H) \ Set.range e) ∪ Set.range (fun i ↦ (e i \ {v i}) ∪ {u}) := h.2.2.2.2.2.2

/-- None of the newly formed edges `(e i \ {v i}) ∪ {u}` already belonged to `E(H)`. -/
theorem movedEdge_notMem_edgeSet {H H' : Hypergraph V} {u : V} {r : ℕ} {e : Fin r → Set V}
    {v : Fin r → V} (h : IsEdgeMove H u e v H') (i : Fin r) :
    (e i \ {v i}) ∪ {u} ∉ E(H) := fun hmem ↦ by
  by_cases hrange : (e i \ {v i}) ∪ {u} ∈ Set.range e
  · obtain ⟨j, hj⟩ := hrange
    exact h.notMem_edge j (hj ▸ Set.mem_union_right _ (Set.mem_singleton u))
  · exact h.movedEdge_notMem_diff i ⟨hmem, hrange⟩

/-- Edge-moving preserves `k`-uniformity in both directions. -/
theorem isUniform_iff {H H' : Hypergraph V} {u : V} {r : ℕ} {e : Fin r → Set V} {v : Fin r → V}
    (h : IsEdgeMove H u e v H') {k : ℕ} : H'.IsUniform k ↔ H.IsUniform k := by
  classical
  have hfin_iff : ∀ i : Fin r, ((e i \ {v i}) ∪ {u}).Finite ↔ (e i).Finite := fun i ↦ by
    refine ⟨fun hf ↦ ?_, fun hf ↦ hf.sdiff.union (Set.finite_singleton u)⟩
    have hsub : e i ⊆ (e i \ {v i}) ∪ {v i} := fun x hx ↦
      if hxv : x = v i then Or.inr (Set.mem_singleton_iff.mpr hxv) else Or.inl ⟨hx, hxv⟩
    exact ((hf.subset Set.subset_union_left).union (Set.finite_singleton (v i))).subset hsub
  have hncard_eq : ∀ i : Fin r, (e i).Finite →
      ((e i \ {v i}) ∪ {u}).ncard = (e i).ncard := fun i hf ↦ by
    have hu_not : u ∉ e i \ {v i} := fun hu ↦ h.notMem_edge i hu.1
    rw [Set.union_singleton, Set.ncard_insert_of_notMem hu_not hf.sdiff,
      Set.ncard_sdiff_singleton_add_one (h.mem_edge i) hf]
  rw [Hypergraph.isUniform_def, Hypergraph.isUniform_def]; constructor
  · intro hU' g hg
    by_cases hgr : g ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hgr
      have hmem' : (e i \ {v i}) ∪ {u} ∈ E(H') := by rw [h.edgeSet_eq]; exact Or.inr ⟨i, rfl⟩
      obtain ⟨hf', hc'⟩ := hU' _ hmem'; have hf : (e i).Finite := (hfin_iff i).mp hf'
      exact ⟨hf, (hncard_eq i hf).symm.trans hc'⟩
    · have hmem' : g ∈ E(H') := by rw [h.edgeSet_eq]; exact Or.inl ⟨hg, hgr⟩
      exact hU' g hmem'
  · intro hU f hf; rw [h.edgeSet_eq] at hf
    rcases hf with ⟨hfE, -⟩ | ⟨i, rfl⟩
    · exact hU f hfE
    · obtain ⟨hfE, hcE⟩ := hU (e i) (h.edge_mem i)
      exact ⟨(hfin_iff i).mpr hfE, (hncard_eq i hfE).trans hcE⟩
end IsEdgeMove

/-- Moving `r` distinct hyperedges `e i ∈ E(H)` that all contain the same source vertex `w` and
omit `u ∈ V(H)` automatically produces pairwise distinct moved hyperedges `(e i \ {w}) ∪ {u}`. -/
theorem isEdgeMove_const_vertex {H H' : Hypergraph V} {u w : V} {r : ℕ} {e : Fin r → Set V}
    (hu : u ∈ V(H)) (hinj : Function.Injective e) (he : ∀ i, e i ∈ E(H) ∧ u ∉ e i ∧ w ∈ e i)
    (hdisj : ∀ i, (e i \ {w}) ∪ {u} ∉ E(H) \ Set.range e) (hV : V(H') = V(H))
    (hE : E(H') = (E(H) \ Set.range e) ∪ Set.range (fun i ↦ (e i \ {w}) ∪ {u})) :
    IsEdgeMove H u e (fun _ ↦ w) H' := by
  refine ⟨hu, hinj, he, fun i j hij ↦ hinj ?_, hdisj, hV, hE⟩
  dsimp only at hij; ext z
  by_cases hzw : z = w
  · subst hzw; simp [(he i).2.2, (he j).2.2]
  · by_cases hzu : z = u
    · subst hzu; simp [(he i).2.1, (he j).2.1]
    · have hz : z ∈ (e i \ {w}) ∪ {u} ↔ z ∈ (e j \ {w}) ∪ {u} := by rw [hij]
      simpa [hzw, hzu] using hz

/-- **Li–Shao–Qi edge-moving spectral radius inequality**: let `H` be a `k`-uniform hypergraph
(`2 ≤ k`), let `H'` be obtained from `H` without multiple hyperedges by moving `r ≥ 1` hyperedges
`e 0, …, e (r - 1)` from `v 0, …, v (r - 1)` to `u`, and let `x` be a Perron vector of `H`. If
`x (v i) ≤ x u` for all `i : Fin r`, then
`hypergraphSpectralRadius k H < hypergraphSpectralRadius k H'`. -/
theorem hypergraphSpectralRadius_lt_of_isEdgeMove {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r)
    {H H' : Hypergraph V} (hU : H.IsUniform k) {u : V} {e : Fin r → Set V} {v : Fin r → V}
    (hmove : IsEdgeMove H u e v H') {x : V → ℝ} (hx : IsPerronVector k H x)
    (hge : ∀ i : Fin r, x (v i) ≤ x u) :
    hypergraphSpectralRadius k H < hypergraphSpectralRadius k H' := by
  classical
  let _ : Fintype V(H) := hx.finite_vertexSet.fintype
  rcases isPerronVector_iff_of_fintype.mp hx with ⟨hne, hx_pos, hx_eig⟩
  let _ : Nonempty V(H) := hne.to_subtype
  let H'' : Hypergraph V :=
    { vertexSet := V(H)
      edgeSet := E(H')
      subset_vertexSet_of_mem_edgeSet' := fun _ hg ↦
        hmove.vertexSet_eq ▸ H'.subset_vertexSet_of_mem_edgeSet hg }
  have hH'' : H' = H'' := Hypergraph.ext hmove.vertexSet_eq rfl; rw [hH'']
  let H₁ : Hypergraph V(H) := onVertexSubtype H; let H₂ : Hypergraph V(H) := onVertexSubtype H''
  have hU₁ : H₁.IsUniform k := isUniform_onVertexSubtype_iff.mpr hU
  have hU₂ : H₂.IsUniform k := isUniform_onVertexSubtype_iff.mpr (hH'' ▸ hmove.isUniform_iff.mpr hU)
  have hρ₁ : hypergraphSpectralRadius k H = H₁.spectralRadius k :=
    hypergraphSpectralRadius_eq_of_fintype k H
  rw [hρ₁, hypergraphSpectralRadius_eq_of_fintype k H'']
  let y : V(H) → ℝ := fun w ↦ x w.1
  have hy_pos : y ∈ Hypermatrix.posOrthant V(H) := fun w ↦ hx_pos w.1 w.2
  set S : ℝ := ∑ w : V(H), y w ^ k
  have hS_pos : 0 < S := Finset.sum_pos (fun w _ ↦ pow_pos (hy_pos w) k) Finset.univ_nonempty
  set c : ℝ := S ^ (-(1 : ℝ) / (k : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hS_pos _
  let xSph : V(H) → ℝ := c • y
  have hx_pos' : xSph ∈ Hypermatrix.posOrthant V(H) := fun w ↦ mul_pos hc_pos (hy_pos w)
  have hx_sph : xSph ∈ Hypermatrix.unitSphereNonneg k V(H) := by
    refine ⟨fun w ↦ (hx_pos' w).le, ?_⟩
    simp only [xSph, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le,
      div_mul_cancel₀ (-1) (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_neg_one,
      inv_mul_cancel₀ hS_pos.ne']
  have hx_eig₁ : (H₁.adjTensor k).IsEigenvector (H₁.spectralRadius k) xSph := by
    rw [← hρ₁]; exact hx_eig.smul (by omega) hc_pos.ne'
  have heval₁ : Hypermatrix.eval (H₁.adjTensor k) xSph = H₁.spectralRadius k :=
    (Hypermatrix.eval_eq_spectralRadius_iff_isEigenvector hk
      (H₁.isSymmetric_adjTensor k) (H₁.isNonneg_adjTensor k) hx_sph).mpr hx_eig₁
  let u₀ : V(H) := ⟨u, hmove.mem_vertexSet⟩
  let v₀ : Fin r → V(H) := fun i ↦
    ⟨v i, H.mem_vertexSet_of_mem_edgeSet (hmove.edge_mem i) (hmove.mem_edge i)⟩
  let f : Fin r → Finset V(H) := fun i ↦ subsetToFinset (H := H) (e i)
  let f' : Fin r → Finset V(H) := fun i ↦ insert u₀ ((f i).erase (v₀ i))
  have hf_img : ∀ i, Subtype.val '' (f i : Set V(H)) = e i := fun i ↦
    image_val_subsetToFinset (H.subset_vertexSet_of_mem_edgeSet (hmove.edge_mem i))
  have hf'_img : ∀ i, Subtype.val '' (f' i : Set V(H)) = (e i \ {v i}) ∪ {u} := fun i ↦ by
    ext z; simp only [f', f, Set.mem_image, Finset.mem_coe, Finset.mem_insert, Finset.mem_erase,
      mem_subsetToFinset_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, rfl | ⟨hw_ne, hw_mem⟩, rfl⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨hw_mem, fun hv ↦ hw_ne (Subtype.ext hv)⟩
    · rintro (⟨hz_mem, hz_ne⟩ | rfl)
      · exact ⟨⟨z, H.mem_vertexSet_of_mem_edgeSet (hmove.edge_mem i) hz_mem⟩,
          Or.inr ⟨fun hw ↦ hz_ne (congrArg Subtype.val hw), hz_mem⟩, rfl⟩
      · exact ⟨u₀, Or.inl rfl, rfl⟩
  have hf_inj : Function.Injective f := fun i j hij ↦
    hmove.injective_edge (by rw [← hf_img i, ← hf_img j, hij])
  have hf'_inj : Function.Injective f' := fun i j hij ↦
    hmove.injective_movedEdge (by dsimp only; rw [← hf'_img i, ← hf'_img j, hij])
  have hu₀_notMem : ∀ i, u₀ ∉ f i := fun i hu ↦ hmove.notMem_edge i (mem_subsetToFinset_iff.mp hu)
  have hv₀_mem : ∀ i, v₀ i ∈ f i := fun i ↦ mem_subsetToFinset_iff.mpr (hmove.mem_edge i)
  let F_old : Finset (Finset V(H)) := Finset.univ.image f
  let F_new : Finset (Finset V(H)) := Finset.univ.image f'
  have hinj_img : ∀ t₁ t₂ : Finset V(H),
      Subtype.val '' (t₁ : Set V(H)) = Subtype.val '' (t₂ : Set V(H)) ↔ t₁ = t₂ :=
    fun _ _ ↦ ⟨fun h ↦ Finset.coe_injective (Set.image_injective.mpr Subtype.val_injective h),
      fun h ↦ h ▸ rfl⟩
  have hFold_sub : F_old ⊆ H₁.edgeFinset := fun s hs ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
    exact Hypergraph.mem_edgeFinset.mpr (mem_onVertexSubtype_edgeSet_iff.mpr
      ((hf_img i).symm ▸ hmove.edge_mem i))
  have hdisj_F : Disjoint (H₁.edgeFinset \ F_old) F_new := by
    rw [Finset.disjoint_left]; intro s hs₁ hs₂; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs₂
    rcases Finset.mem_sdiff.mp hs₁ with ⟨hm₁, hnot⟩
    have hE₁ : (e i \ {v i}) ∪ {u} ∈ E(H) := by
      rw [← hf'_img i]; exact mem_onVertexSubtype_edgeSet_iff.mp (Hypergraph.mem_edgeFinset.mp hm₁)
    exact hmove.movedEdge_notMem_diff i ⟨hE₁, fun ⟨j, hj⟩ ↦ hnot (Finset.mem_image.mpr
      ⟨j, Finset.mem_univ j, (hinj_img _ _).mp (by rw [hf_img j, hf'_img i, hj])⟩)⟩
  have hedge₂ : H₂.edgeFinset = (H₁.edgeFinset \ F_old) ∪ F_new := by
    ext s; simp only [Hypergraph.mem_edgeFinset, H₂, H'', mem_onVertexSubtype_edgeSet_iff,
      hmove.edgeSet_eq, Set.mem_union, Set.mem_sdiff, Set.mem_range, Finset.mem_union,
      Finset.mem_sdiff, F_old, F_new, Finset.mem_image, Finset.mem_univ, true_and]
    refine or_congr (and_congr_right fun _ ↦ not_congr ?_) ?_
    · exact ⟨fun ⟨i, hi⟩ ↦ Exists.intro i ((hinj_img _ _).mp (by rw [hf_img i, hi])),
        fun ⟨i, hi⟩ ↦ Exists.intro i (by rw [← hi, hf_img i])⟩
    · exact ⟨fun ⟨i, hi⟩ ↦ Exists.intro i ((hinj_img _ _).mp (by rw [hf'_img i, hi])),
        fun ⟨i, hi⟩ ↦ Exists.intro i (by rw [← hi, hf'_img i])⟩
  have heval_le :
      Hypermatrix.eval (H₁.adjTensor k) xSph ≤ Hypermatrix.eval (H₂.adjTensor k) xSph := by
    rw [H₁.eval_adjTensor (by omega) hU₁ xSph, H₂.eval_adjTensor (by omega) hU₂ xSph, hedge₂,
      Finset.sum_union hdisj_F, ← Finset.sum_sdiff hFold_sub]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Nat.cast_nonneg k)
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h), Finset.sum_image (fun _ _ _ _ h ↦ hf'_inj h)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hu₀_not : u₀ ∉ (f i).erase (v₀ i) := fun hm ↦ hu₀_notMem i (Finset.mem_of_mem_erase hm)
    rw [← Finset.mul_prod_erase (f i) xSph (hv₀_mem i)]
    change xSph (v₀ i) * (∏ w ∈ (f i).erase (v₀ i), xSph w) ≤
      ∏ w ∈ insert u₀ ((f i).erase (v₀ i)), xSph w
    rw [Finset.prod_insert hu₀_not]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hge i) hc_pos.le)
      (Finset.prod_nonneg fun w _ ↦ (hx_pos' w).le)
  have hρ_le : H₁.spectralRadius k ≤ H₂.spectralRadius k := heval₁ ▸ heval_le.trans
    (Hypermatrix.eval_le_spectralRadius hk (H₂.isSymmetric_adjTensor k)
      (H₂.isNonneg_adjTensor k) hx_sph)
  refine lt_of_le_of_ne hρ_le fun hρ_eq ↦ ?_
  have heval₂ : Hypermatrix.eval (H₂.adjTensor k) xSph = H₂.spectralRadius k :=
    le_antisymm (Hypermatrix.eval_le_spectralRadius hk (H₂.isSymmetric_adjTensor k)
      (H₂.isNonneg_adjTensor k) hx_sph) (by linarith [heval₁, heval_le, hρ_eq])
  have hx_eig₂ : (H₂.adjTensor k).IsEigenvector (H₂.spectralRadius k) xSph :=
    (Hypermatrix.eval_eq_spectralRadius_iff_isEigenvector hk
      (H₂.isSymmetric_adjTensor k) (H₂.isNonneg_adjTensor k) hx_sph).mp heval₂
  have hc_eq : Hypermatrix.contract (H₂.adjTensor k) xSph u₀ =
      Hypermatrix.contract (H₁.adjTensor k) xSph u₀ := by
    rw [congrFun hx_eig₂.2 u₀, congrFun hx_eig₁.2 u₀, hρ_eq]
  have hinc₂ : H₂.incEdgeFinset u₀ = H₁.incEdgeFinset u₀ ∪ F_new := by
    ext s; simp only [Hypergraph.mem_incEdgeFinset, Finset.mem_union,
      ← Hypergraph.mem_edgeFinset, hedge₂, Finset.mem_sdiff]
    refine ⟨?_, ?_⟩
    · rintro ⟨(⟨hs₁, _⟩ | hs₂), hu⟩
      · exact Or.inl ⟨hs₁, hu⟩
      · exact Or.inr hs₂
    · rintro (⟨hs₁, hu⟩ | hs₂)
      · refine ⟨Or.inl ⟨hs₁, fun hsF ↦ ?_⟩, hu⟩
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hsF; exact hu₀_notMem i hu
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs₂
        exact ⟨Or.inr hs₂, Finset.mem_insert_self u₀ _⟩
  have hdisj_inc : Disjoint (H₁.incEdgeFinset u₀) F_new := by
    rw [Finset.disjoint_left]; intro s hs₁ hs₂
    rcases Hypergraph.mem_incEdgeFinset.mp hs₁ with ⟨hsE₁, hu⟩
    have hs_not : s ∉ F_old := fun hsF ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hsF; exact hu₀_notMem i hu
    exact Finset.disjoint_left.mp hdisj_F
      (Finset.mem_sdiff.mpr ⟨Hypergraph.mem_edgeFinset.mpr hsE₁, hs_not⟩) hs₂
  have hdiff_pos : 0 < Hypermatrix.contract (H₂.adjTensor k) xSph u₀ -
      Hypermatrix.contract (H₁.adjTensor k) xSph u₀ := by
    rw [H₂.contract_adjTensor_apply (by omega) hU₂ xSph u₀,
      H₁.contract_adjTensor_apply (by omega) hU₁ xSph u₀, hinc₂, Finset.sum_union hdisj_inc,
      add_sub_cancel_left, Finset.sum_image (fun _ _ _ _ h ↦ hf'_inj h)]
    exact Finset.sum_pos (fun _ _ ↦ Finset.prod_pos fun w _ ↦ hx_pos' w)
      ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  linarith [hc_eq]
end EdgeMove
end Papers.arxiv_2605_14882
