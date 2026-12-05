module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, Christopher
   Hojny, Marco Lübbecke, "Branch-and-price strikes back for the k-vertex cut problem",
   arXiv:2602.04984, https://arxiv.org/abs/2602.04984v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.List.Lex
public import Papers.arxiv_2602_04984.MasterProblem

import Mathlib.Tactic.Linarith

/-!
# Automorphism Symmetries and Lexicographic Symmetry Breaking for the $k$-VCP

Formalizes Section 3.2, Proposition 5, and
the Appendix A proof of Proposition 5 of Ciccarelli, Furini, Hojny, and Lübbecke
(`arXiv:2602.04984v2`):

## Main declarations

- **Automorphisms and Proposition 5:** `IsCostAutomorphism`,
  `permVec`, `permLambda`, `allCliques_perm_invariant`, `zigBaseStar_perm_invariant_of_cliqueInv`,
  and unconditional projected `x`-symmetry `zigBaseStar_x_perm_invariant`.
- **Global and dynamic partial lexicographic symmetry breaking:**
  `lexGeq`, `lexGeq_iff_first_diff`, `exists_opt_zigBaseStarEqVertex_lexGeq`, `partialLexGeq`,
  `BranchTree`, `FollowsBranch`, `partialLexInvariant`, and
  `exists_branchTree_leaf_partialLexGeq`.

## Source correspondence

- Section 3.2, Proposition 5, and
  Appendix A.

## Formalization Notes

Proposition 5 states full `(x, λ)`-symmetry of `\zigbases` over an arbitrary edge-covering clique
family `C'`, implicitly assuming `C'` is closed under `γ`. Counterexamples appear in
`Counterexamples.lean` and `README.md#formalization-notes`; both `γ`-invariant full symmetry and
unconditional
projected `x`-symmetry (sufficing for global and branching-tree lexicographic symmetry breaking)
are proved here.
-/

public section

namespace Papers.arxiv_2602_04984

open scoped BigOperators

section AutomorphismsAndSymmetry

variable {V : Type*}

/-- A graph automorphism `γ : G ≃g G` preserves vertex costs `c`. -/
def IsCostAutomorphism (G : SimpleGraph V) (c : V → ℝ) (γ : G ≃g G) : Prop :=
  ∀ v : V, c (γ v) = c v

lemma isCostAutomorphism_def (G : SimpleGraph V) (c : V → ℝ) (γ : G ≃g G) :
    IsCostAutomorphism G c γ = ∀ v : V, c (γ v) = c v := (rfl)

@[simp, grind =]
lemma isCostAutomorphism_iff {G : SimpleGraph V} {c : V → ℝ} {γ : G ≃g G} :
    IsCostAutomorphism G c γ ↔ ∀ v : V, c (γ v) = c v := Iff.rfl

lemma isCostAutomorphism_refl (G : SimpleGraph V) (c : V → ℝ) :
    IsCostAutomorphism G c SimpleGraph.Iso.refl := fun _ ↦ rfl

lemma isCostAutomorphism_symm {G : SimpleGraph V} {c : V → ℝ} {γ : G ≃g G}
    (hγ : IsCostAutomorphism G c γ) : IsCostAutomorphism G c γ.symm := fun v ↦ by
  simpa using (hγ (γ.symm v)).symm

/-- Permutation action `γ(x)_v := x_{γ⁻¹(v)}` on vertex vectors. -/
def permVec (γ : Equiv.Perm V) (x : V → ℝ) : V → ℝ := fun v ↦ x (γ.symm v)

lemma permVec_def (γ : Equiv.Perm V) (x : V → ℝ) : permVec γ x = fun v ↦ x (γ.symm v) := (rfl)

@[simp, grind =]
lemma permVec_apply (γ : Equiv.Perm V) (x : V → ℝ) (v : V) : permVec γ x v = x (γ.symm v) := (rfl)

@[simp]
lemma permVec_id (x : V → ℝ) : permVec (1 : Equiv.Perm V) x = x := (rfl)

lemma permVec_mul (γ₁ γ₂ : Equiv.Perm V) (x : V → ℝ) :
    permVec (γ₁ * γ₂) x = permVec γ₁ (permVec γ₂ x) := by
  ext v; simp [permVec_apply, ← Equiv.Perm.inv_def, mul_inv_rev]

/-- Permutation action `γ(λ)_S := λ_{γ⁻¹(S)}` on cluster-weight functions. -/
def permLambda (γ : Equiv.Perm V) (lam : Finset V → ℝ) : Finset V → ℝ :=
  fun S ↦ lam (S.map γ.symm.toEmbedding)

lemma permLambda_def (γ : Equiv.Perm V) (lam : Finset V → ℝ) :
    permLambda γ lam = fun S ↦ lam (S.map γ.symm.toEmbedding) := (rfl)

@[simp, grind =]
lemma permLambda_apply (γ : Equiv.Perm V) (lam : Finset V → ℝ) (S : Finset V) :
    permLambda γ lam S = lam (S.map γ.symm.toEmbedding) := (rfl)

@[simp]
lemma permLambda_id (lam : Finset V → ℝ) : permLambda (1 : Equiv.Perm V) lam = lam := by
  ext S; simp [permLambda_apply, show S.map (1 : Equiv.Perm V).symm.toEmbedding = S from
    by ext v; simp [← Equiv.Perm.inv_def]]

lemma permLambda_mul (γ₁ γ₂ : Equiv.Perm V) (lam : Finset V → ℝ) :
    permLambda (γ₁ * γ₂) lam = permLambda γ₁ (permLambda γ₂ lam) := by
  ext S; simp [permLambda_apply, Finset.map_map]; rfl

lemma permLambda_empty (γ : Equiv.Perm V) (lam : Finset V → ℝ) :
    permLambda γ lam ∅ = lam ∅ := by simp [permLambda_apply]

private lemma finset_map_symm_cancel (γ : Equiv.Perm V) (S : Finset V) :
    (S.map γ.toEmbedding).map γ.symm.toEmbedding = S := by
  rw [Finset.map_map]; convert Finset.map_refl; ext v; simp

section SumInvariance

variable [Fintype V]

lemma sum_cost_permVec' {c : V → ℝ} {γ : Equiv.Perm V} (hγ : ∀ v : V, c (γ v) = c v)
    (x : V → ℝ) : ∑ v : V, c v * permVec γ x v = ∑ v : V, c v * x v :=
  (Fintype.sum_equiv γ (fun v ↦ c v * x v) (fun v ↦ c v * permVec γ x v)
    (fun v ↦ by simp [permVec_apply, hγ v])).symm

lemma sum_cost_permVec {G : SimpleGraph V} {c : V → ℝ} {γ : G ≃g G}
    (hγ : IsCostAutomorphism G c γ) (x : V → ℝ) :
    ∑ v : V, c v * permVec γ.toEquiv x v = ∑ v : V, c v * x v :=
  sum_cost_permVec' (isCostAutomorphism_iff.mp hγ) x

lemma sum_nonemptySubsets_permLambda (γ : Equiv.Perm V) (lam : Finset V → ℝ) :
    ∑ S ∈ nonemptySubsets V, permLambda γ lam S = ∑ S ∈ nonemptySubsets V, lam S :=
  Finset.sum_bij (fun S _ ↦ S.map γ.symm.toEmbedding)
    (fun _ hS ↦ mem_nonemptySubsets_iff.mpr (mem_nonemptySubsets_iff.mp hS).map)
    (fun _ _ _ _ h ↦ Finset.map_injective γ.symm.toEmbedding h)
    (fun T hT ↦ ⟨T.map γ.toEmbedding,
      mem_nonemptySubsets_iff.mpr (mem_nonemptySubsets_iff.mp hT).map,
      finset_map_symm_cancel γ T⟩)
    (fun _ _ ↦ rfl)

lemma sum_vertexSubsets_permLambda [DecidableEq V] (γ : Equiv.Perm V) (lam : Finset V → ℝ)
    (v : V) :
    ∑ S ∈ vertexSubsets v, permLambda γ lam S = ∑ S ∈ vertexSubsets (γ.symm v), lam S :=
  Finset.sum_bij (fun S _ ↦ S.map γ.symm.toEmbedding) (fun _ hS ↦
      mem_vertexSubsets_iff.mpr (Finset.mem_map.mpr ⟨v, mem_vertexSubsets_iff.mp hS, rfl⟩))
    (fun _ _ _ _ h ↦ Finset.map_injective γ.symm.toEmbedding h)
    (fun T hT ↦ ⟨T.map γ.toEmbedding, mem_vertexSubsets_iff.mpr
        (Finset.mem_map.mpr ⟨γ.symm v, mem_vertexSubsets_iff.mp hT, by simp⟩),
      finset_map_symm_cancel γ T⟩)
    (fun _ _ ↦ rfl)

lemma sum_intersectingSubsets_permLambda [DecidableEq V] (γ : Equiv.Perm V) (lam : Finset V → ℝ)
    (C : Finset V) :
    ∑ S ∈ intersectingSubsets C, permLambda γ lam S =
      ∑ S ∈ intersectingSubsets (C.map γ.symm.toEmbedding), lam S :=
  Finset.sum_bij (fun S _ ↦ S.map γ.symm.toEmbedding)
    (fun _ hS ↦ let ⟨hSne, w, hw⟩ := mem_intersectingSubsets_iff.mp hS
      let ⟨hwS, hwC⟩ := Finset.mem_inter.mp hw
      mem_intersectingSubsets_iff.mpr ⟨hSne.map, γ.symm w, Finset.mem_inter.mpr
        ⟨Finset.mem_map.mpr ⟨w, hwS, rfl⟩, Finset.mem_map.mpr ⟨w, hwC, rfl⟩⟩⟩)
    (fun _ _ _ _ h ↦ Finset.map_injective _ h)
    (fun T hT ↦ let ⟨hTne, w, hw⟩ := mem_intersectingSubsets_iff.mp hT
      let ⟨hwT, hwC⟩ := Finset.mem_inter.mp hw
      let ⟨u, huC, huw⟩ := Finset.mem_map.mp hwC
      ⟨T.map γ.toEmbedding, mem_intersectingSubsets_iff.mpr ⟨hTne.map, u, Finset.mem_inter.mpr
        ⟨Finset.mem_map.mpr ⟨w, hwT, by rw [← huw]; simp⟩, huC⟩⟩, finset_map_symm_cancel γ T⟩)
    (fun _ _ ↦ rfl)

end SumInvariance

section CliqueAutomorphismInvariance

variable [Fintype V] [DecidableEq V]

private lemma perm_map_inv_mem_of_inv {α : Type*} (γ : Equiv.Perm α) {F : Finset (Finset α)}
    (hinv : ∀ C ∈ F, C.map γ.toEmbedding ∈ F) {C : Finset α} (hC : C ∈ F) :
    C.map γ.symm.toEmbedding ∈ F := by
  classical
  have himg : F.image (fun S ↦ S.map γ.toEmbedding) = F := Finset.eq_of_subset_of_card_le
    (fun S hS ↦ let ⟨T, hT, h⟩ := Finset.mem_image.mp hS; h ▸ hinv T hT)
    (Finset.card_image_of_injective _ fun _ _ h ↦ Finset.map_injective _ h).ge
  obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.mp (himg.symm ▸ hC)
  exact (hTeq ▸ finset_map_symm_cancel γ T).symm ▸ hT

omit [DecidableEq V] in
lemma allCliques_perm_invariant {G : SimpleGraph V} (γ : G ≃g G) :
    ∀ C ∈ allCliques G, C.map γ.toEquiv.toEmbedding ∈ allCliques G := by
  intro C hC; rw [mem_allCliques_iff] at hC ⊢; intro a ha b hb hab
  obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
  obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
  exact γ.map_adj_iff.mpr (hC ha' hb' fun h ↦ hab (by simp [h]))

private lemma iff_6 {A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ E₁ E₂ F₁ F₂ : Prop}
    (hA : A₁ ↔ A₂) (hB : B₁ ↔ B₂) (hC : C₁ ↔ C₂) (hD : D₁ ↔ D₂) (hE : E₁ ↔ E₂) (hF : F₁ ↔ F₂) :
    (A₁ ∧ B₁ ∧ C₁ ∧ D₁ ∧ E₁ ∧ F₁) ↔ (A₂ ∧ B₂ ∧ C₂ ∧ D₂ ∧ E₂ ∧ F₂) :=
  hA.and (hB.and (hC.and (hD.and (hE.and hF))))

/-- **Clique-invariant symmetry:** if `γ` is a cost automorphism and
`C'` is `γ`-invariant, then `(permVec γ.toEquiv x, permLambda γ.toEquiv lam)` preserves objective
and feasibility for `IsZigBaseStarSol`, `IsZigBaseStarEqVertexSol`, `IsZigBaseStarBinarySol`,
`IsZigBaseContSol`, and `IsZigBaseSol`. -/
theorem zigBaseStar_perm_invariant_of_cliqueInv {G : SimpleGraph V} {c : V → ℝ} {γ : G ≃g G}
    (hγ : IsCostAutomorphism G c γ) {C' : Finset (Finset V)}
    (hC'inv : ∀ C ∈ C', C.map γ.toEquiv.toEmbedding ∈ C') (k : ℕ) (x : V → ℝ)
    (lam : Finset V → ℝ) :
    ∑ v : V, c v * permVec γ.toEquiv x v = ∑ v : V, c v * x v ∧
    (IsZigBaseStarSol C' k x lam ↔
      IsZigBaseStarSol C' k (permVec γ.toEquiv x) (permLambda γ.toEquiv lam)) ∧
    (IsZigBaseStarEqVertexSol C' k x lam ↔
      IsZigBaseStarEqVertexSol C' k (permVec γ.toEquiv x) (permLambda γ.toEquiv lam)) ∧
    (IsZigBaseStarBinarySol C' k x lam ↔
      IsZigBaseStarBinarySol C' k (permVec γ.toEquiv x) (permLambda γ.toEquiv lam)) ∧
    (IsZigBaseContSol G k x lam ↔
      IsZigBaseContSol G k (permVec γ.toEquiv x) (permLambda γ.toEquiv lam)) ∧
    (IsZigBaseSol G k x lam ↔
      IsZigBaseSol G k (permVec γ.toEquiv x) (permLambda γ.toEquiv lam)) := by
  let e := γ.toEquiv; let x' := permVec e x; let l' := permLambda e lam
  have h0 : lam ∅ = 0 ↔ l' ∅ = 0 := by dsimp [l']; rw [permLambda_empty]
  have hx01 : (∀ v : V, x v = 0 ∨ x v = 1) ↔ (∀ v : V, x' v = 0 ∨ x' v = 1) :=
    ⟨fun h v ↦ h (e.symm v), fun h v ↦ by simpa [x', permVec_apply] using h (e v)⟩
  have hl_pred : ∀ P : ℝ → Prop, (∀ S ∈ nonemptySubsets V, P (lam S)) ↔
      (∀ S ∈ nonemptySubsets V, P (l' S)) := fun P ↦
    ⟨fun h S hS ↦ h _ (mem_nonemptySubsets_iff.mpr (mem_nonemptySubsets_iff.mp hS).map),
      fun h S hS ↦ by
        simpa [l', permLambda_apply, finset_map_symm_cancel] using
          h (S.map e.toEmbedding) (mem_nonemptySubsets_iff.mpr (mem_nonemptySubsets_iff.mp hS).map)⟩
  have hsum_all : ∑ S ∈ nonemptySubsets V, l' S = ∑ S ∈ nonemptySubsets V, lam S :=
    sum_nonemptySubsets_permLambda e lam
  have hv_pred : ∀ P : ℝ → Prop, (∀ v : V, P (∑ S ∈ vertexSubsets v, lam S + x v)) ↔
      (∀ v : V, P (∑ S ∈ vertexSubsets v, l' S + x' v)) := fun P ↦
    ⟨fun h v ↦ by rw [sum_vertexSubsets_permLambda]; exact h (e.symm v), fun h v ↦ by
      have h1 := h (e v); dsimp only [l', x'] at h1
      rwa [sum_vertexSubsets_permLambda, permVec_apply, e.symm_apply_apply] at h1⟩
  have hC_inv : ∀ F : Finset (Finset V), (∀ C ∈ F, C.map e.toEmbedding ∈ F) →
      ((∀ C ∈ F, ∑ S ∈ intersectingSubsets C, lam S ≤ 1) ↔
        (∀ C ∈ F, ∑ S ∈ intersectingSubsets C, l' S ≤ 1)) := fun F hF ↦
    ⟨fun h C hC ↦ by
        rw [sum_intersectingSubsets_permLambda]; exact h _ (perm_map_inv_mem_of_inv e hF hC),
      fun h C hC ↦ by
        have h1 := h (C.map e.toEmbedding) (hF C hC); dsimp only [l'] at h1
        rwa [sum_intersectingSubsets_permLambda, finset_map_symm_cancel] at h1⟩
  have hk_le : (k : ℝ) ≤ ∑ S ∈ nonemptySubsets V, lam S ↔
      (k : ℝ) ≤ ∑ S ∈ nonemptySubsets V, l' S := by rw [hsum_all]
  have hk_eq : ∑ S ∈ nonemptySubsets V, lam S = k ↔
      ∑ S ∈ nonemptySubsets V, l' S = k := by rw [hsum_all]
  have hl_nn := hl_pred (0 ≤ ·); have hl_bin := hl_pred (fun r ↦ r = 0 ∨ r = 1)
  have hv_le := hv_pred (1 ≤ ·); have hv_eq := hv_pred (· = 1)
  have hC' := hC_inv C' hC'inv; have hAll := hC_inv (allCliques G) (allCliques_perm_invariant γ)
  refine ⟨sum_cost_permVec hγ x, iff_6 h0 hx01 hl_nn hk_le hv_le hC', ?_, ?_,
    iff_6 h0 hx01 hl_nn hk_eq hv_eq hAll, iff_6 h0 hx01 hl_bin hk_eq hv_eq hAll⟩
  · rw [isZigBaseStarEqVertexSol_def, isZigBaseStarEqVertexSol_def]
    exact iff_6 h0 hx01 hl_nn hk_le hv_eq hC'
  · rw [isZigBaseStarBinarySol_def, isZigBaseStarBinarySol_def]
    exact iff_6 h0 hx01 hl_bin hk_le hv_le hC'

omit [Fintype V] [DecidableEq V] in
lemma remainingComponents_map_equiv {G : SimpleGraph V} (γ : G ≃g G) (V₀ : Finset V) :
    remainingComponents G (V₀.map γ.toEquiv.toEmbedding) = remainingComponents G V₀ := by
  have hbij : Set.BijOn γ ((V₀ : Set V)ᶜ) (((V₀.map γ.toEquiv.toEmbedding : Finset V) : Set V)ᶜ) :=
    ⟨fun _ hv h ↦ hv <| by
        obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp (Finset.mem_coe.mp h); exact γ.injective hae ▸ ha,
      fun _ _ _ _ h ↦ γ.injective h, fun w hw ↦ ⟨γ.symm w, fun h ↦ hw (Finset.mem_coe.mpr
        (Finset.mem_map.mpr ⟨γ.symm w, h, γ.apply_symm_apply w⟩)), γ.apply_symm_apply w⟩⟩
  let iso := γ.induce hbij
  let e : (remainingGraph G V₀).ConnectedComponent ≃
      (remainingGraph G (V₀.map γ.toEquiv.toEmbedding)).ConnectedComponent :=
    { toFun := SimpleGraph.ConnectedComponent.map iso.toHom
      invFun := SimpleGraph.ConnectedComponent.map iso.symm.toHom
      left_inv := fun C ↦ C.ind fun x ↦ by simp [iso.symm_apply_apply x]
      right_inv := fun C ↦ C.ind fun x ↦ by simp [iso.apply_symm_apply x] }
  rw [remainingComponents_def, remainingComponents_def, Nat.card_congr e]

omit [Fintype V] [DecidableEq V] in
lemma isKVertexCut_map_equiv {G : SimpleGraph V} (γ : G ≃g G) (k : ℕ) (V₀ : Finset V) :
    IsKVertexCut G k V₀ ↔ IsKVertexCut G k (V₀.map γ.toEquiv.toEmbedding) := by
  simp [isKVertexCut_iff, remainingComponents_map_equiv]

omit [Fintype V] [DecidableEq V] in
lemma cutCost_map_eq {G : SimpleGraph V} {c : V → ℝ} {γ : G ≃g G}
    (hγ : IsCostAutomorphism G c γ) (V₀ : Finset V) :
    cutCost c (V₀.map γ.toEquiv.toEmbedding) = cutCost c V₀ := by
  rw [cutCost_def, cutCost_def, Finset.sum_map]
  exact Finset.sum_congr rfl fun v _ ↦ isCostAutomorphism_iff.mp hγ v

omit [DecidableEq V] in
private lemma filter_permVec_eq_one (γ : Equiv.Perm V) (x : V → ℝ) :
    Finset.univ.filter (fun v ↦ permVec γ x v = 1) =
      (Finset.univ.filter (fun v ↦ x v = 1)).map γ.toEmbedding := by
  ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, permVec_apply, Finset.mem_map,
    Equiv.toEmbedding_apply]
  exact ⟨fun h ↦ ⟨γ.symm v, h, γ.apply_symm_apply v⟩,
    fun ⟨w, hw, hweq⟩ ↦ by rwa [← hweq, γ.symm_apply_apply]⟩

/-- **Projected `x`-symmetry:** for ANY edge-covering clique family
`C'` (not necessarily `γ`-invariant), a cost automorphism `γ` preserves `k`-vertex cuts, `cutCost`,
objective `∑ v, c v * x v`, and projected `x`-feasibility for `IsZigBaseStarEqVertexSol`. -/
theorem zigBaseStar_x_perm_invariant {G : SimpleGraph V} {C' : Finset (Finset V)}
    (hC' : IsEdgeCoveringCliques G C') {c : V → ℝ} {γ : G ≃g G}
    (hγ : IsCostAutomorphism G c γ) {k : ℕ} (hk : 1 ≤ k) (V₀ : Finset V) (x : V → ℝ) :
    (IsKVertexCut G k V₀ ↔ IsKVertexCut G k (V₀.map γ.toEquiv.toEmbedding)) ∧
    cutCost c (V₀.map γ.toEquiv.toEmbedding) = cutCost c V₀ ∧
    ∑ v : V, c v * permVec γ.toEquiv x v = ∑ v : V, c v * x v ∧
    ((∃ lam, IsZigBaseStarEqVertexSol C' k x lam) ↔
      (∃ lam', IsZigBaseStarEqVertexSol C' k (permVec γ.toEquiv x) lam')) := by
  refine ⟨isKVertexCut_map_equiv γ k V₀, cutCost_map_eq hγ V₀, sum_cost_permVec hγ x, ?_⟩
  rw [zigBaseStarEqVertex_iff_isKVertexCut hC' hk, zigBaseStarEqVertex_iff_isKVertexCut hC' hk,
    filter_permVec_eq_one, ← isKVertexCut_map_equiv γ]
  refine ⟨fun ⟨hx, hc⟩ ↦ ⟨fun v ↦ hx (γ.symm v), hc⟩, fun ⟨hx, hc⟩ ↦ ⟨fun v ↦ ?_, hc⟩⟩
  have hv := hx (γ v); rw [permVec_apply] at hv
  change x (γ.symm (γ v)) = 0 ∨ x (γ.symm (γ v)) = 1 at hv; rwa [γ.symm_apply_apply] at hv

end CliqueAutomorphismInvariance

end AutomorphismsAndSymmetry

section LexicographicSymmetryBreaking

/-- Global lexicographic comparison `x ⪰ y` on `V → ℝ`, ordered by `LinearOrder V`. -/
def lexGeq {V : Type*} [Fintype V] [LinearOrder V] (x y : V → ℝ) : Prop :=
  (Finset.univ.sort (· ≤ ·)).map y ≤ (Finset.univ.sort (· ≤ ·)).map x

lemma lexGeq_def {V : Type*} [Fintype V] [LinearOrder V] (x y : V → ℝ) :
    lexGeq x y = ((Finset.univ.sort (· ≤ ·)).map y ≤ (Finset.univ.sort (· ≤ ·)).map x) := (rfl)

@[simp, grind =]
lemma lexGeq_iff {V : Type*} [Fintype V] [LinearOrder V] {x y : V → ℝ} :
    lexGeq x y ↔ (Finset.univ.sort (· ≤ ·)).map y ≤ (Finset.univ.sort (· ≤ ·)).map x := Iff.rfl

lemma lexGeq_refl {V : Type*} [Fintype V] [LinearOrder V] (x : V → ℝ) : lexGeq x x := le_rfl

lemma lexGeq_trans {V : Type*} [Fintype V] [LinearOrder V] {x y z : V → ℝ}
    (hxy : lexGeq x y) (hyz : lexGeq y z) : lexGeq x z := le_trans hyz hxy

lemma lexGeq_total {V : Type*} [Fintype V] [LinearOrder V] (x y : V → ℝ) :
    lexGeq x y ∨ lexGeq y x :=
  le_total ((Finset.univ.sort (· ≤ ·)).map y) ((Finset.univ.sort (· ≤ ·)).map x)

private lemma list_lex_le_iff_first_diff {V : Type*} [LinearOrder V] (l : List V)
    (hl : l.Pairwise (· < ·)) (x y : V → ℝ) :
    l.map y ≤ l.map x ↔
      (∀ v ∈ l, x v = y v) ∨ ∃ v ∈ l, (∀ w ∈ l, w < v → x w = y w) ∧ y v < x v := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : ∀ w ∈ l, a < w := fun w hw ↦ List.rel_of_pairwise_cons hl hw
    rw [List.map_cons, List.map_cons]
    rcases lt_trichotomy (y a) (x a) with hya | hyx | hxy
    · exact iff_of_true (le_of_lt (show List.Lex (· < ·) (y a :: l.map y) (x a :: l.map x) from
        .rel hya)) (.inr ⟨a, .head _, fun w hw hwa ↦ ((List.mem_cons.mp hw).elim
          (fun h ↦ (h ▸ hwa).false) (fun hw' ↦ lt_asymm (ha w hw') hwa)).elim, hya⟩)
    · rw [hyx, le_iff_lt_or_eq]
      change List.Lex (· < ·) (x a :: l.map y) (x a :: l.map x) ∨ _ ↔ _
      rw [List.lex_cons_iff, List.cons.injEq]; simp only [true_and]
      change l.map y < l.map x ∨ l.map y = l.map x ↔ _
      rw [← le_iff_lt_or_eq, ih hl.tail]
      refine ⟨fun h ↦ h.elim (fun hEq ↦ .inl fun w hw ↦
          (List.mem_cons.mp hw).elim (· ▸ hyx.symm) (hEq w))
        fun ⟨v, hv, hp, hlt⟩ ↦ .inr ⟨v, .tail _ hv, fun w hw hwv ↦
          (List.mem_cons.mp hw).elim (· ▸ hyx.symm) fun hw' ↦ hp w hw' hwv, hlt⟩,
        fun h ↦ h.elim (fun hEq ↦ .inl fun w hw ↦ hEq w (.tail _ hw))
        fun ⟨v, hv, hp, hlt⟩ ↦ ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact absurd hlt (by simp [hyx])
      · exact .inr ⟨v, hv', fun w hw hwv ↦ hp w (.tail _ hw) hwv, hlt⟩
    · refine iff_of_false (not_le_of_gt (show List.Lex (· < ·) (x a :: l.map x) (y a :: l.map y)
        from .rel hxy)) ?_
      rintro (hEq | ⟨v, hv, hp, hlt⟩)
      · exact hxy.ne (hEq a (.head _))
      · rcases List.mem_cons.mp hv with rfl | hv'
        · exact lt_asymm hxy hlt
        · exact hxy.ne (hp a (.head _) (ha v hv'))

lemma lexGeq_iff_first_diff {V : Type*} [Fintype V] [LinearOrder V] {x y : V → ℝ} :
    lexGeq x y ↔ x = y ∨ ∃ v : V, (∀ w : V, w < v → x w = y w) ∧ y v < x v := by
  let l := (Finset.univ : Finset V).sort (· ≤ ·)
  have hl_mem : ∀ v : V, v ∈ l := fun v ↦ (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ v)
  have hl_pw : l.Pairwise (· < ·) := List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
    lt_of_le_of_ne (List.pairwise_iff_getElem.mp (Finset.pairwise_sort _ (· ≤ ·)) i j hi hj hij)
      fun heq ↦ hij.ne (((Finset.univ.sort_nodup (· ≤ ·)).getElem_inj_iff).mp heq)
  rw [lexGeq_iff, list_lex_le_iff_first_diff l hl_pw x y]
  exact ⟨fun h ↦ h.elim (fun hEq ↦ .inl (funext fun v ↦ hEq v (hl_mem v)))
      fun ⟨v, _, hprev, hlt⟩ ↦ .inr ⟨v, fun w hw ↦ hprev w (hl_mem w) hw, hlt⟩,
    fun h ↦ h.elim (fun heq ↦ heq ▸ .inl fun _ _ ↦ rfl)
      fun ⟨v, hprev, hlt⟩ ↦ .inr ⟨v, hl_mem v, fun w _ hw ↦ hprev w hw, hlt⟩⟩

private lemma closure_iso_preserves {V : Type*} {G : SimpleGraph V} {c : V → ℝ}
    {Γ : Set (G ≃g G)} (hΓ : ∀ γ ∈ Γ, IsCostAutomorphism G c γ)
    {g : Equiv.Perm V} (hg : g ∈ Subgroup.closure (RelIso.toEquiv '' Γ)) :
    (∀ v : V, c (g v) = c v) ∧ (∀ u v : V, G.Adj (g u) (g v) ↔ G.Adj u v) := by
  induction hg using Subgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨γ, hγΓ, rfl⟩ := hx
    exact ⟨isCostAutomorphism_iff.mp (hΓ γ hγΓ), fun _ _ ↦ γ.map_rel_iff⟩
  | one => exact ⟨fun _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩
  | mul _ y _ _ ihx ihy =>
    exact ⟨fun v ↦ (ihx.1 (y v)).trans (ihy.1 v), fun u v ↦ (ihx.2 (y u) (y v)).trans (ihy.2 u v)⟩
  | inv x _ ihx =>
    exact ⟨fun v ↦ by simpa using (ihx.1 (x.symm v)).symm,
      fun u v ↦ by simpa using (ihx.2 (x.symm u) (x.symm v)).symm⟩

private def equivToGraphIso {V : Type*} {G : SimpleGraph V} (g : Equiv.Perm V)
    (hadj : ∀ u v : V, G.Adj (g u) (g v) ↔ G.Adj u v) : G ≃g G := ⟨g, hadj _ _⟩

/-- **Global lexicographic symmetry-breaking theorem:** for any finite
graph `G`, edge-covering cliques `C'`, `1 ≤ k`, cost-preserving automorphisms `Γ`, and feasible
`(x₀, lam₀)` of `IsZigBaseStarEqVertexSol C' k`, there exists `g ∈ Subgroup.closure (RelIso.toEquiv
'' Γ)` such that `x* := permVec g x₀` preserves feasibility and objective (and optimality if `x₀` is
optimal) and satisfies `∀ γ ∈ Γ, lexGeq x* (permVec γ.toEquiv x*)`. -/
theorem exists_opt_zigBaseStarEqVertex_lexGeq {V : Type*} [Fintype V] [LinearOrder V]
    [DecidableEq V] {G : SimpleGraph V} {C' : Finset (Finset V)}
    (hC' : IsEdgeCoveringCliques G C') (c : V → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (Γ : Set (G ≃g G)) (hΓ : ∀ γ ∈ Γ, IsCostAutomorphism G c γ)
    (x₀ : V → ℝ) (lam₀ : Finset V → ℝ) (hfeas : IsZigBaseStarEqVertexSol C' k x₀ lam₀) :
    ∃ (g : Equiv.Perm V) (lamStar : Finset V → ℝ),
      g ∈ Subgroup.closure (RelIso.toEquiv '' Γ) ∧
      let xStar := permVec g x₀
      IsZigBaseStarEqVertexSol C' k xStar lamStar ∧
      ∑ v : V, c v * xStar v = ∑ v : V, c v * x₀ v ∧
      (∀ γ ∈ Γ, lexGeq xStar (permVec γ.toEquiv xStar)) ∧
      ((∀ x' lam', IsZigBaseStarEqVertexSol C' k x' lam' →
          ∑ v : V, c v * x₀ v ≤ ∑ v : V, c v * x' v) →
        ∀ x' lam', IsZigBaseStarEqVertexSol C' k x' lam' →
          ∑ v : V, c v * xStar v ≤ ∑ v : V, c v * x' v) := by
  classical
  let H := Subgroup.closure (RelIso.toEquiv '' Γ)
  let _ : Fintype H := Subtype.fintype (· ∈ H)
  let key : H → List ℝ := fun g ↦ (Finset.univ.sort (· ≤ ·)).map (permVec g.1 x₀)
  obtain ⟨gMax, _, hgMax⟩ := (Finset.univ : Finset H).exists_max_image key ⟨1, Finset.mem_univ _⟩
  obtain ⟨hc_g, hadj_g⟩ := closure_iso_preserves hΓ gMax.2
  have hinv := zigBaseStar_x_perm_invariant hC'
    (isCostAutomorphism_iff.mpr hc_g : IsCostAutomorphism G c (equivToGraphIso gMax.1 hadj_g))
    hk ∅ x₀
  obtain ⟨lamStar, hsolStar⟩ := hinv.2.2.2.mp ⟨lam₀, hfeas⟩
  refine ⟨gMax.1, lamStar, gMax.2, hsolStar, hinv.2.2.1, fun γ hγΓ ↦ ?_,
    fun hopt x' lam' hx' ↦ hinv.2.2.1.symm ▸ hopt x' lam' hx'⟩
  simpa [lexGeq_iff, key, permVec_mul] using hgMax ⟨γ.toEquiv * gMax.1,
    H.mul_mem (Subgroup.subset_closure ⟨γ, hγΓ, rfl⟩) gMax.2⟩ (Finset.mem_univ _)

/-- Partial lexicographic comparison along an ordered branching sequence `seq : List V`. -/
def partialLexGeq {V : Type*} (seq : List V) (x y : V → ℝ) : Prop := seq.map y ≤ seq.map x

lemma partialLexGeq_def {V : Type*} (seq : List V) (x y : V → ℝ) :
    partialLexGeq seq x y = (seq.map y ≤ seq.map x) := (rfl)

@[simp, grind =]
lemma partialLexGeq_iff {V : Type*} {seq : List V} {x y : V → ℝ} :
    partialLexGeq seq x y ↔ seq.map y ≤ seq.map x := Iff.rfl

lemma partialLexGeq_nil {V : Type*} (x y : V → ℝ) : partialLexGeq ([] : List V) x y := le_rfl

private lemma list_lex_append_of_length_eq {α : Type*} {r : α → α → Prop} :
    ∀ {a b : List α}, a.length = b.length → ∀ c d : List α,
      List.Lex r a b → List.Lex r (a ++ c) (b ++ d)
  | _ :: _, _ :: _, _, _, _, .rel h => .rel h
  | _ :: _, _ :: _, hlen, _, _, .cons h =>
    .cons (list_lex_append_of_length_eq (by simpa using hlen) _ _ h)
  | [], _ :: _, hlen, _, _, .nil => by simp at hlen

private lemma list_append_singleton_le_iff {α : Type*} [LinearOrder α] {a b : List α}
    (hlen : a.length = b.length) (u w : α) :
    a ++ [u] ≤ b ++ [w] ↔ a < b ∨ (a = b ∧ u ≤ w) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact iff_of_true (le_of_lt (show List.Lex (· < ·) (a ++ [u]) (b ++ [w]) from
      list_lex_append_of_length_eq hlen _ _ hab)) (.inl hab)
  · suffices h : a ++ [u] ≤ a ++ [w] ↔ u ≤ w by simpa using h
    induction a with
    | nil =>
      rw [List.nil_append, List.nil_append, le_iff_lt_or_eq]
      change List.Lex (· < ·) [u] [w] ∨ [u] = [w] ↔ u ≤ w
      simp [le_iff_lt_or_eq]
    | cons x xs ih =>
      rw [List.cons_append, List.cons_append, le_iff_lt_or_eq]
      change List.Lex (· < ·) (x :: (xs ++ [u])) (x :: (xs ++ [w])) ∨ _ ↔ _
      rw [List.lex_cons_iff, List.cons.injEq]
      simp only [true_and]; change xs ++ [u] < xs ++ [w] ∨ xs ++ [u] = xs ++ [w] ↔ _
      rw [← le_iff_lt_or_eq]; exact ih rfl
  · exact iff_of_false (not_le_of_gt (show List.Lex (· < ·) (b ++ [w]) (a ++ [u]) from
      list_lex_append_of_length_eq hlen.symm _ _ hba))
      fun h ↦ h.elim (lt_asymm hba) fun ⟨heq, _⟩ ↦ hba.ne' heq

lemma partialLexGeq_append_singleton {V : Type*} (seq : List V) (v : V) (x y : V → ℝ) :
    partialLexGeq (seq ++ [v]) x y ↔
      (seq.map y < seq.map x) ∨ (seq.map y = seq.map x ∧ y v ≤ x v) := by
  rw [partialLexGeq_iff, List.map_append, List.map_append, List.map_singleton, List.map_singleton]
  exact list_append_singleton_le_iff (by simp) (y v) (x v)

/-- Binary branch-and-bound tree branching on `x v ∈ {0, 1}`. -/
inductive BranchTree (V : Type*)
  /-- Terminal leaf of a binary branching tree. -/
  | leaf : BranchTree V
  /-- Internal node branching on `x v = 0` (`zeroBranch`) versus `x v = 1` (`oneBranch`). -/
  | node (v : V) (zeroBranch oneBranch : BranchTree V) : BranchTree V

/-- `x` follows a root-to-leaf path of `t`. -/
def FollowsBranch {V : Type*} : BranchTree V → (V → ℝ) → Prop
  | .leaf, _ => True
  | .node v b₀ b₁, x => (x v = 0 ∧ FollowsBranch b₀ x) ∨ (x v = 1 ∧ FollowsBranch b₁ x)

lemma followsBranch_def {V : Type*} (t : BranchTree V) (x : V → ℝ) :
    FollowsBranch t x = match t with
      | .leaf => True
      | .node v b₀ b₁ => (x v = 0 ∧ FollowsBranch b₀ x) ∨ (x v = 1 ∧ FollowsBranch b₁ x) := by
  cases t <;> rfl

@[simp, grind =]
lemma followsBranch_leaf {V : Type*} (x : V → ℝ) : FollowsBranch (.leaf : BranchTree V) x ↔ True :=
  Iff.rfl

@[simp, grind =]
lemma followsBranch_node {V : Type*} (v : V) (b₀ b₁ : BranchTree V) (x : V → ℝ) :
    FollowsBranch (.node v b₀ b₁) x ↔
      (x v = 0 ∧ FollowsBranch b₀ x) ∨ (x v = 1 ∧ FollowsBranch b₁ x) := Iff.rfl

/-- `x` follows a root-to-leaf branch of `t` along which every node `b` with path `seq_b`
satisfies `∀ γ ∈ Γ, partialLexGeq seq_b x (permVec γ.toEquiv x)`. -/
def partialLexInvariant {V : Type*} {G : SimpleGraph V} (Γ : Set (G ≃g G)) :
    BranchTree V → List V → (V → ℝ) → Prop
  | .leaf, seq, x => ∀ γ ∈ Γ, partialLexGeq seq x (permVec γ.toEquiv x)
  | .node v b₀ b₁, seq, x =>
      (∀ γ ∈ Γ, partialLexGeq seq x (permVec γ.toEquiv x)) ∧
      (∀ γ ∈ Γ, partialLexGeq (seq ++ [v]) x (permVec γ.toEquiv x)) ∧
      ((x v = 0 ∧ partialLexInvariant Γ b₀ (seq ++ [v]) x) ∨
       (x v = 1 ∧ partialLexInvariant Γ b₁ (seq ++ [v]) x))

lemma partialLexInvariant_def {V : Type*} {G : SimpleGraph V} (Γ : Set (G ≃g G))
    (t : BranchTree V) (seq : List V) (x : V → ℝ) :
    partialLexInvariant Γ t seq x = match t with
      | .leaf => ∀ γ ∈ Γ, partialLexGeq seq x (permVec γ.toEquiv x)
      | .node v b₀ b₁ =>
          (∀ γ ∈ Γ, partialLexGeq seq x (permVec γ.toEquiv x)) ∧
          (∀ γ ∈ Γ, partialLexGeq (seq ++ [v]) x (permVec γ.toEquiv x)) ∧
          ((x v = 0 ∧ partialLexInvariant Γ b₀ (seq ++ [v]) x) ∨
           (x v = 1 ∧ partialLexInvariant Γ b₁ (seq ++ [v]) x)) := by
  cases t <;> rfl

@[simp, grind =]
lemma partialLexInvariant_leaf {V : Type*} {G : SimpleGraph V} (Γ : Set (G ≃g G))
    (seq : List V) (x : V → ℝ) :
    partialLexInvariant Γ .leaf seq x ↔ ∀ γ ∈ Γ, partialLexGeq seq x (permVec γ.toEquiv x) :=
  Iff.rfl

@[simp, grind =]
lemma partialLexInvariant_node {V : Type*} {G : SimpleGraph V} (Γ : Set (G ≃g G))
    (v : V) (b₀ b₁ : BranchTree V) (seq : List V) (x : V → ℝ) :
    partialLexInvariant Γ (.node v b₀ b₁) seq x ↔
      (∀ γ ∈ Γ, partialLexGeq seq x (permVec γ.toEquiv x)) ∧
      (∀ γ ∈ Γ, partialLexGeq (seq ++ [v]) x (permVec γ.toEquiv x)) ∧
      ((x v = 0 ∧ partialLexInvariant Γ b₀ (seq ++ [v]) x) ∨
       (x v = 1 ∧ partialLexInvariant Γ b₁ (seq ++ [v]) x)) := Iff.rfl

lemma partialLexInvariant_followsBranch {V : Type*} {G : SimpleGraph V} {Γ : Set (G ≃g G)}
    {t : BranchTree V} {seq : List V} {x : V → ℝ} (h : partialLexInvariant Γ t seq x) :
    FollowsBranch t x := by
  induction t generalizing seq with
  | leaf => trivial
  | node _ _ _ ih₀ ih₁ => exact h.2.2.imp (fun ⟨hv, hb⟩ ↦ ⟨hv, ih₀ hb⟩) fun ⟨hv, hb⟩ ↦ ⟨hv, ih₁ hb⟩

private lemma branchTree_ind {V : Type*} [Finite V] {G : SimpleGraph V} (Γ : Set (G ≃g G))
    (x₀ : V → ℝ) (hx01 : ∀ v : V, x₀ v = 0 ∨ x₀ v = 1) (t : BranchTree V) (seq : List V)
    (g₀ : Equiv.Perm V) (hg₀ : g₀ ∈ Subgroup.closure (RelIso.toEquiv '' Γ))
    (hmax : ∀ g ∈ Subgroup.closure (RelIso.toEquiv '' Γ),
      partialLexGeq seq (permVec g₀ x₀) (permVec g x₀)) :
    ∃ g ∈ Subgroup.closure (RelIso.toEquiv '' Γ),
      seq.map (permVec g x₀) = seq.map (permVec g₀ x₀) ∧
      partialLexInvariant Γ t seq (permVec g x₀) := by
  classical
  let H := Subgroup.closure (RelIso.toEquiv '' Γ)
  let _ : Fintype H := Fintype.ofFinite H
  induction t generalizing seq g₀ with
  | leaf => exact ⟨g₀, hg₀, rfl, fun γ hγΓ ↦ by
      simpa [permVec_mul] using
        hmax (γ.toEquiv * g₀) (H.mul_mem (Subgroup.subset_closure ⟨γ, hγΓ, rfl⟩) hg₀)⟩
  | node v b₀ b₁ ih₀ ih₁ =>
    let key : H → List ℝ := fun g ↦ (seq ++ [v]).map (permVec g.1 x₀)
    obtain ⟨g₁, _, hg₁⟩ :=
      (Finset.univ : Finset H).exists_max_image key ⟨⟨g₀, hg₀⟩, Finset.mem_univ _⟩
    have hg₁_max : ∀ g ∈ H, partialLexGeq (seq ++ [v]) (permVec g₁.1 x₀) (permVec g x₀) :=
      fun g hg ↦ hg₁ ⟨g, hg⟩ (Finset.mem_univ _)
    have hseq_eq : seq.map (permVec g₁.1 x₀) = seq.map (permVec g₀ x₀) :=
      le_antisymm (hmax g₁.1 g₁.2) (by
        by_contra! hlt
        exact not_lt_of_ge (hg₁ ⟨g₀, hg₀⟩ (Finset.mem_univ _))
          (show List.Lex (· < ·) (key g₁) (key ⟨g₀, hg₀⟩) by
            simpa [key, List.map_append] using list_lex_append_of_length_eq (by simp)
              [permVec g₁.1 x₀ v] [permVec g₀ x₀ v] hlt))
    have step : ∀ {b : BranchTree V},
        (∀ seq g₀, g₀ ∈ H → (∀ g ∈ H, partialLexGeq seq (permVec g₀ x₀) (permVec g x₀)) →
          ∃ g ∈ H, seq.map (permVec g x₀) = seq.map (permVec g₀ x₀) ∧
            partialLexInvariant Γ b seq (permVec g x₀)) →
        ∃ g ∈ H, seq.map (permVec g x₀) = seq.map (permVec g₀ x₀) ∧
          (∀ γ ∈ Γ, partialLexGeq seq (permVec g x₀) (permVec γ.toEquiv (permVec g x₀))) ∧
          (∀ γ ∈ Γ, partialLexGeq (seq ++ [v]) (permVec g x₀)
            (permVec γ.toEquiv (permVec g x₀))) ∧
          permVec g x₀ v = permVec g₁.1 x₀ v ∧
          partialLexInvariant Γ b (seq ++ [v]) (permVec g x₀) := fun ihb ↦ by
        obtain ⟨gStar, hgStar, hseq'eq, hinv⟩ := ihb (seq ++ [v]) g₁.1 g₁.2 hg₁_max
        have hseq'eq' : seq.map (permVec gStar x₀) ++ [permVec gStar x₀ v] =
            seq.map (permVec g₁.1 x₀) ++ [permVec g₁.1 x₀ v] := by
          simpa [List.map_append] using hseq'eq
        have hsplit := List.append_inj hseq'eq' (by simp)
        refine ⟨gStar, hgStar, hsplit.1.trans hseq_eq, fun γ hγΓ ↦ ?_, fun γ hγΓ ↦ ?_,
          by simpa using congrArg List.head? hsplit.2, hinv⟩
        · simpa [partialLexGeq_iff, hsplit.1, hseq_eq, permVec_mul] using
            hmax (γ.toEquiv * gStar) (H.mul_mem (Subgroup.subset_closure ⟨γ, hγΓ, rfl⟩) hgStar)
        · simpa [partialLexGeq_iff, hseq'eq, permVec_mul] using
            hg₁_max (γ.toEquiv * gStar) (H.mul_mem (Subgroup.subset_closure ⟨γ, hγΓ, rfl⟩) hgStar)
    rcases hx01 (g₁.1.symm v) with hv0 | hv1
    · obtain ⟨g, hg, heq, h1, h2, hv, hi⟩ := step ih₀
      exact ⟨g, hg, heq, h1, h2, .inl ⟨hv.trans hv0, hi⟩⟩
    · obtain ⟨g, hg, heq, h1, h2, hv, hi⟩ := step ih₁
      exact ⟨g, hg, heq, h1, h2, .inr ⟨hv.trans hv1, hi⟩⟩

/-- **Ostrowski / van Doornmalen–Hojny dynamic partial-lex symmetry-breaking theorem:** for any
binary `BranchTree V`, cost automorphisms `Γ`, and feasible
`(x₀, lam₀)` of `IsZigBaseStarEqVertexSol C' k`, there exists `g ∈ Subgroup.closure (RelIso.toEquiv
'' Γ)` such that `x* := permVec g x₀` preserves feasibility and objective (and optimality if `x₀` is
optimal), follows a root-to-leaf branch of `t`, and satisfies `partialLexInvariant Γ t [] x*`. -/
theorem exists_branchTree_leaf_partialLexGeq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C' : Finset (Finset V)} (hC' : IsEdgeCoveringCliques G C')
    (c : V → ℝ) {k : ℕ} (hk : 1 ≤ k) (Γ : Set (G ≃g G))
    (hΓ : ∀ γ ∈ Γ, IsCostAutomorphism G c γ) (t : BranchTree V) (x₀ : V → ℝ)
    (lam₀ : Finset V → ℝ) (hfeas : IsZigBaseStarEqVertexSol C' k x₀ lam₀) :
    ∃ (g : Equiv.Perm V) (lamStar : Finset V → ℝ),
      g ∈ Subgroup.closure (RelIso.toEquiv '' Γ) ∧
      let xStar := permVec g x₀
      IsZigBaseStarEqVertexSol C' k xStar lamStar ∧
      ∑ v : V, c v * xStar v = ∑ v : V, c v * x₀ v ∧
      FollowsBranch t xStar ∧ partialLexInvariant Γ t [] xStar ∧
      ((∀ x' lam', IsZigBaseStarEqVertexSol C' k x' lam' →
          ∑ v : V, c v * x₀ v ≤ ∑ v : V, c v * x' v) →
        ∀ x' lam', IsZigBaseStarEqVertexSol C' k x' lam' →
          ∑ v : V, c v * xStar v ≤ ∑ v : V, c v * x' v) := by
  obtain ⟨g, hg, _, hinv⟩ := branchTree_ind Γ x₀ hfeas.2.1 t [] 1 (Subgroup.one_mem _)
    (fun _ _ ↦ partialLexGeq_nil _ _)
  obtain ⟨hc_g, hadj_g⟩ := closure_iso_preserves hΓ hg
  have hp := zigBaseStar_x_perm_invariant hC'
    (isCostAutomorphism_iff.mpr hc_g : IsCostAutomorphism G c (equivToGraphIso g hadj_g)) hk ∅ x₀
  obtain ⟨lamStar, hsolStar⟩ := hp.2.2.2.mp ⟨lam₀, hfeas⟩
  exact ⟨g, lamStar, hg, hsolStar, hp.2.2.1, partialLexInvariant_followsBranch hinv, hinv,
    fun hopt x' lam' hx' ↦ hp.2.2.1.symm ▸ hopt x' lam' hx'⟩

end LexicographicSymmetryBreaking

end Papers.arxiv_2602_04984
