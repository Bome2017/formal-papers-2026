module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shirin Alimirzaei, Dave Witte Morris,
   "Isomorphisms of abelian Cayley graphs with their natural edge-colouring", arXiv:2609.09563v1,
   https://arxiv.org/abs/2609.09563v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2609_09563.Defs

import Papers.arxiv_2609_09563.Compactness
import Papers.arxiv_2609_09563.Preliminaries

/-!
# Chromatic Isomorphisms of Connected Abelian Cayley Graphs

This module proves the main structural theorem on chromatic isomorphisms between connected abelian
Cayley graphs and its immediate corollaries:

* **Finite generating-set decomposition
  (`IsChromaticIso.exists_isColourPreservingAut_addEquiv_of_finite`)**: when $S_1$ is finite
  and $\mathrm{Cay}(G_1; S_1)$ is connected, every chromatic isomorphism
  $\varphi \colon \mathrm{Cay}(G_1; S_1) \simeq_g \mathrm{Cay}(G_2; S_2)$ factors as
  $\varphi = \tau \circ \alpha$ for a colour-preserving automorphism $\alpha$ of
  $\mathrm{Cay}(G_1; S_1)$ and a group isomorphism $\tau \colon G_1 \simeq_+ G_2$.
* **General chromatic isomorphism decomposition
  (`IsChromaticIso.exists_isColourPreservingAut_addEquiv`)**: extends the factorization to arbitrary
  connected abelian Cayley graphs via propositional compactness.
* **Reverse-order factorization (`IsChromaticIso.exists_addEquiv_isColourPreservingAut`)**: every
  chromatic isomorphism also factors as $\varphi = \alpha' \circ \tau'$ for a group isomorphism
  $\tau' \colon G_1 \simeq_+ G_2$ satisfying $\tau'(S_1) = S_2$ and a colour-preserving
  automorphism $\alpha'$ of $\mathrm{Cay}(G_2; S_2)$.
* **Order-two displacement factorization and fixed generators**: every colour-preserving
  automorphism of a connected abelian Cayley graph factors as $\tau \circ \alpha$ where $\tau$ is
  an affine colour-preserving automorphism and $\alpha$ is a colour-preserving automorphism fixing
  $0$ with $2(\alpha(g) - g) = 0$ for all $g$
  (`SimpleGraph.IsColourPreservingAut.exists_affine_comp_orderTwo`), and any such $\alpha$ fixes
  every generator $s \in S$ of additive order $\neq 4$
  (`SimpleGraph.IsColourPreservingAut.fix_of_addOrderOf_ne_four`).
* **Group-isomorphism determination (`SimpleGraph.nonempty_addEquiv_of_isChromaticIso`)**: if there
  is a chromatic isomorphism from a connected abelian Cayley graph of $G_1$ to an abelian Cayley
  graph of $G_2$, then $G_1 \simeq_+ G_2$.

## Main declarations

* `SimpleGraph.IsChromaticIso.exists_isColourPreservingAut_addEquiv_of_finite`
* `SimpleGraph.IsChromaticIso.exists_isColourPreservingAut_addEquiv`
* `SimpleGraph.IsChromaticIso.exists_addEquiv_isColourPreservingAut`
* `SimpleGraph.IsColourPreservingAut.exists_affine_comp_orderTwo`
* `SimpleGraph.IsColourPreservingAut.fix_of_addOrderOf_ne_four`
* `SimpleGraph.IsColourPreservingAut.fix_of_addOrderOf_ne_four_of_le_two`
* `SimpleGraph.nonempty_addEquiv_of_isChromaticIso`

## Source correspondence

Corresponds to Section 1 (Theorem 1.2 `\label{ChromIso}`, Corollary 1.3
`\label{ChromIsoImpliesGIso}`) and Section 3 (Proof of Theorem 1.2 `\label{ChromIso}` Steps 1--4
and Remarks 3.2(1)--(2)) of Shirin Alimirzaei and Dave Witte Morris,
*Isomorphisms of abelian Cayley graphs with their natural edge-colouring* (`arXiv:2609.09563`).
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2609_09563

open SimpleGraph

section FiniteChromIso

universe u₁ u₂

private def agreeSet {G₁ : Type u₁} {G₂ : Type u₂} [AddGroup G₁] [AddGroup G₂]
    (φ : G₁ → G₂) (s : G₁) : Set G₁ :=
  {g : G₁ | cayleyStepFun φ g s = φ s}

private def goodSet {G₁ : Type u₁} {G₂ : Type u₂} [AddGroup G₁] [AddGroup G₂]
    (S₁ : Set G₁) (φ : G₁ → G₂) : Set G₁ :=
  {s ∈ S₁ | ∀ g : G₁, cayleyStepFun φ g s = φ s}

private lemma cayleyStepFun_zero_of_apply_zero
    {G₁ : Type u₁} {G₂ : Type u₂} [AddGroup G₁] [AddGroup G₂]
    {φ : G₁ → G₂} (hφ0 : φ 0 = 0) (s : G₁) :
    cayleyStepFun φ 0 s = φ s := by
  rw [cayleyStepFun_def, hφ0, neg_zero, zero_add, zero_add]

private lemma exists_witness_of_not_mem_goodSet
    {G₁ : Type u₁} {G₂ : Type u₂} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    (hc₁ : (addCayley S₁).Connected)
    {φ : addCayley S₁ ≃g addCayley S₂} (hφ : IsChromaticIso S₁ S₂ φ) (hφ0 : φ 0 = 0)
    {s : G₁} (hs : s ∈ S₁) (hs_not : s ∉ goodSet S₁ φ) :
    ∃ (h t : G₁), t ∈ S₁ ∧
      cayleyStepFun φ h s ≠ φ s ∧
      cayleyStepFun φ (h + t) s = φ s ∧
      addOrderOf s = 4 ∧
      addOrderOf t = 4 ∧
      2 • s = 2 • t ∧
      cayleyStepFun φ (h + s) t ≠ cayleyStepFun φ h t := by
  have hnot_all : ¬ ∀ g : G₁, cayleyStepFun φ g s = φ s := fun h_all ↦
    hs_not ⟨hs, h_all⟩
  obtain ⟨b, hb⟩ := not_forall.mp hnot_all
  have h0 : cayleyStepFun φ 0 s = φ s := cayleyStepFun_zero_of_apply_zero hφ0 s
  obtain ⟨h, t, ht, hnh, hht⟩ := exists_not_and_add_of_connected hS₁ hc₁
    (P := fun x ↦ cayleyStepFun φ x s = φ s) h0 hb
  have hneq : cayleyStepFun φ (h + t) s ≠ cayleyStepFun φ h s := by
    rw [hht]
    exact Ne.symm hnh
  obtain ⟨hs4, ht4, h2st, _, _, _, hneq_t⟩ :=
    hφ.order_four_of_cayleyStepFun_add_ne hS₁ hS₂ hs ht hneq
  exact ⟨h, t, ht, hnh, hht, hs4, ht4, h2st, hneq_t⟩

private noncomputable def swapTwoNsmulSet {G₁ : Type u₁} {G₂ : Type u₂}
    [AddCommGroup G₁] [AddCommGroup G₂] (φ : G₁ → G₂) (s t : G₁) : Set G₁ :=
  {g : G₁ | cayleyStepFun φ g s ≠ φ s ∧ cayleyStepFun φ g t ≠ φ t}

private noncomputable def swapTwoNsmulFun {G₁ : Type u₁} {G₂ : Type u₂}
    [AddCommGroup G₁] [AddCommGroup G₂] (φ : G₁ → G₂) (s t : G₁) (g : G₁) : G₁ := by
  classical exact if g ∈ swapTwoNsmulSet φ s t then g + 2 • s else g

private lemma swapTwoNsmulFun_of_mem
    {G₁ : Type u₁} {G₂ : Type u₂} [AddCommGroup G₁] [AddCommGroup G₂]
    {φ : G₁ → G₂} {s t g : G₁} (hg : g ∈ swapTwoNsmulSet φ s t) :
    swapTwoNsmulFun φ s t g = g + 2 • s := by
  classical
  change (if g ∈ swapTwoNsmulSet φ s t then g + 2 • s else g) = g + 2 • s
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hg hnot

private lemma swapTwoNsmulFun_of_notMem
    {G₁ : Type u₁} {G₂ : Type u₂} [AddCommGroup G₁] [AddCommGroup G₂]
    {φ : G₁ → G₂} {s t g : G₁} (hg : g ∉ swapTwoNsmulSet φ s t) :
    swapTwoNsmulFun φ s t g = g := by
  classical
  change (if g ∈ swapTwoNsmulSet φ s t then g + 2 • s else g) = g
  exact ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hg

private lemma swapTwoNsmulSet_add_two_nsmul_iff
    {G₁ : Type u₁} {G₂ : Type u₂} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    {φ : addCayley S₁ ≃g addCayley S₂} (hφ : IsChromaticIso S₁ S₂ φ)
    {s t : G₁} (hs : s ∈ S₁) (ht : t ∈ S₁) (h2st : 2 • s = 2 • t) (g : G₁) :
    g + 2 • s ∈ swapTwoNsmulSet φ s t ↔ g ∈ swapTwoNsmulSet φ s t := by
  have hs_shift : cayleyStepFun φ (g + 2 • s) s = cayleyStepFun φ g s := by
    rw [two_nsmul, ← two_zsmul]
    exact hφ.cayleyStepFun_add_zsmul hS₁ hS₂ g hs 2
  have ht_shift : cayleyStepFun φ (g + 2 • s) t = cayleyStepFun φ g t := by
    rw [h2st, two_nsmul, ← two_zsmul]
    exact hφ.cayleyStepFun_add_zsmul hS₁ hS₂ g ht 2
  change (cayleyStepFun φ (g + 2 • s) s ≠ φ s ∧ cayleyStepFun φ (g + 2 • s) t ≠ φ t) ↔
    (cayleyStepFun φ g s ≠ φ s ∧ cayleyStepFun φ g t ≠ φ t)
  rw [hs_shift, ht_shift]

private lemma swapTwoNsmulFun_invol
    {G₁ : Type u₁} {G₂ : Type u₂} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    {φ : addCayley S₁ ≃g addCayley S₂} (hφ : IsChromaticIso S₁ S₂ φ)
    {s t : G₁} (hs : s ∈ S₁) (ht : t ∈ S₁) (hs4 : addOrderOf s = 4)
    (h2st : 2 • s = 2 • t) (g : G₁) :
    swapTwoNsmulFun φ s t (swapTwoNsmulFun φ s t g) = g := by
  have h4s : 4 • s = 0 := by
    rw [← hs4]
    exact addOrderOf_nsmul_eq_zero s
  by_cases hg : g ∈ swapTwoNsmulSet φ s t
  · have hshift : g + 2 • s ∈ swapTwoNsmulSet φ s t :=
      (swapTwoNsmulSet_add_two_nsmul_iff hS₁ hS₂ hφ hs ht h2st g).mpr hg
    rw [swapTwoNsmulFun_of_mem hg, swapTwoNsmulFun_of_mem hshift, add_assoc, ← add_nsmul]
    have h4 : 2 + 2 = 4 := rfl
    rw [h4, h4s, add_zero]
  · rw [swapTwoNsmulFun_of_notMem hg, swapTwoNsmulFun_of_notMem hg]

private lemma swapTwoNsmulFun_edge_step
    {G₁ : Type u₁} {G₂ : Type u₂} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    {φ : addCayley S₁ ≃g addCayley S₂} (hφ : IsChromaticIso S₁ S₂ φ)
    {s t : G₁} (hs : s ∈ S₁) (ht : t ∈ S₁) (h2st : 2 • s = 2 • t)
    (g : G₁) {u : G₁} (hu : u ∈ S₁) :
    swapTwoNsmulFun φ s t (g + u) - swapTwoNsmulFun φ s t g = u ∨
      swapTwoNsmulFun φ s t (g + u) - swapTwoNsmulFun φ s t g = -u := by
  have h_diff_ne : g ∈ swapTwoNsmulSet φ s t → g + u ∉ swapTwoNsmulSet φ s t →
      2 • s = 2 • u := by
    intro hg hgu
    by_cases hgs : cayleyStepFun φ (g + u) s = φ s
    · have hneq : cayleyStepFun φ (g + u) s ≠ cayleyStepFun φ g s := by
        rw [hgs]; exact Ne.symm hg.1
      exact (hφ.order_four_of_cayleyStepFun_add_ne hS₁ hS₂ hs hu hneq).2.2.1
    · have hgt : cayleyStepFun φ (g + u) t = φ t := by
        by_contra hnt
        exact hgu ⟨hgs, hnt⟩
      have hneq : cayleyStepFun φ (g + u) t ≠ cayleyStepFun φ g t := by
        rw [hgt]; exact Ne.symm hg.2
      rw [h2st]
      exact (hφ.order_four_of_cayleyStepFun_add_ne hS₁ hS₂ ht hu hneq).2.2.1
  have h_diff_ne' : g ∉ swapTwoNsmulSet φ s t → g + u ∈ swapTwoNsmulSet φ s t →
      addOrderOf u = 4 ∧ 2 • s = 2 • u := by
    intro hg hgu
    by_cases hgs : cayleyStepFun φ g s = φ s
    · have hneq : cayleyStepFun φ (g + u) s ≠ cayleyStepFun φ g s := by
        rw [hgs]; exact hgu.1
      obtain ⟨_, hu4, h2su, _⟩ :=
        hφ.order_four_of_cayleyStepFun_add_ne hS₁ hS₂ hs hu hneq
      exact ⟨hu4, h2su⟩
    · have hgt : cayleyStepFun φ g t = φ t := by
        by_contra hnt
        exact hg ⟨hgs, hnt⟩
      have hneq : cayleyStepFun φ (g + u) t ≠ cayleyStepFun φ g t := by
        rw [hgt]; exact hgu.2
      obtain ⟨_, hu4, h2tu, _⟩ :=
        hφ.order_four_of_cayleyStepFun_add_ne hS₁ hS₂ ht hu hneq
      exact ⟨hu4, h2st.trans h2tu⟩
  by_cases hg : g ∈ swapTwoNsmulSet φ s t <;> by_cases hgu : g + u ∈ swapTwoNsmulSet φ s t
  · left
    rw [swapTwoNsmulFun_of_mem hgu, swapTwoNsmulFun_of_mem hg, add_right_comm, add_sub_cancel_left]
  · right
    rw [swapTwoNsmulFun_of_notMem hgu, swapTwoNsmulFun_of_mem hg, h_diff_ne hg hgu, two_nsmul]
    rw [add_sub_add_left_eq_sub, sub_add_eq_sub_sub, sub_self, zero_sub]
  · right
    obtain ⟨hu4, h2su⟩ := h_diff_ne' hg hgu
    have h4u : 4 • u = 0 := by rw [← hu4]; exact addOrderOf_nsmul_eq_zero u
    rw [swapTwoNsmulFun_of_mem hgu, swapTwoNsmulFun_of_notMem hg, h2su]
    apply eq_neg_of_add_eq_zero_left
    rw [add_assoc, add_sub_cancel_left, add_right_comm, ← two_nsmul, ← add_nsmul]
    exact h4u
  · left
    rw [swapTwoNsmulFun_of_notMem hgu, swapTwoNsmulFun_of_notMem hg, add_sub_cancel_left]

private noncomputable def swapTwoNsmulIso
    {G₁ : Type u₁} {G₂ : Type u₂} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    {φ : addCayley S₁ ≃g addCayley S₂} (hφ : IsChromaticIso S₁ S₂ φ)
    {s t : G₁} (hs : s ∈ S₁) (ht : t ∈ S₁) (hs4 : addOrderOf s = 4)
    (h2st : 2 • s = 2 • t) :
    addCayley S₁ ≃g addCayley S₁ :=
  let α₀ := swapTwoNsmulFun φ s t
  have h_invol : ∀ g : G₁, α₀ (α₀ g) = g :=
    swapTwoNsmulFun_invol hS₁ hS₂ hφ hs ht hs4 h2st
  have h_fwd : ∀ a b : G₁, (addCayley S₁).Adj a b → (addCayley S₁).Adj (α₀ a) (α₀ b) := by
    intro a b hadj
    obtain ⟨hne, hu⟩ := (addCayley_adj_of_neg_eq hS₁).mp hadj
    set u : G₁ := -a + b
    have hab : a + u = b := add_neg_cancel_left a b
    have hstep := swapTwoNsmulFun_edge_step hS₁ hS₂ hφ hs ht h2st a hu
    rw [hab] at hstep
    rw [addCayley_adj_of_neg_eq hS₁]
    refine ⟨fun heq ↦ hne ?_, ?_⟩
    · have := congrArg α₀ heq
      rwa [h_invol, h_invol] at this
    · have hdiff : -α₀ a + α₀ b = α₀ b - α₀ a := neg_add_eq_sub (α₀ a) (α₀ b)
      rw [hdiff]
      rcases hstep with h1 | h1
      · exact h1 ▸ hu
      · exact h1 ▸ (neg_eq_self_iff_forall_neg_mem.mp hS₁) u hu
  { toFun := α₀
    invFun := α₀
    left_inv := h_invol
    right_inv := h_invol
    map_rel_iff' := fun {a b} ↦
      ⟨fun hadj ↦ by simpa [h_invol] using h_fwd (α₀ a) (α₀ b) hadj, h_fwd a b⟩ }

private lemma swapTwoNsmulIso_props
    {G₁ : Type u₁} {G₂ : Type u₂} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    {φ : addCayley S₁ ≃g addCayley S₂} (hφ : IsChromaticIso S₁ S₂ φ) (hφ0 : φ 0 = 0)
    {s t : G₁} (hs : s ∈ S₁) (ht : t ∈ S₁) (hs4 : addOrderOf s = 4)
    (h2st : 2 • s = 2 • t) :
    let α := swapTwoNsmulIso hS₁ hS₂ hφ hs ht hs4 h2st
    IsColourPreservingAut S₁ α ∧ α 0 = 0 ∧ (∀ g : G₁, 2 • (α g - g) = 0) ∧
      ∀ g : G₁, α g = swapTwoNsmulFun φ s t g := by
  intro α
  have h4s : 4 • s = 0 := by rw [← hs4]; exact addOrderOf_nsmul_eq_zero s
  refine ⟨?_, ?_, ?_, fun _ ↦ rfl⟩
  · rw [isColourPreservingAut_iff]
    intro g r hr
    have hstep : α (g + r) - α g = r ∨ α (g + r) - α g = -r :=
      swapTwoNsmulFun_edge_step hS₁ hS₂ hφ hs ht h2st g hr
    rcases hstep with h1 | h1
    · exact Or.inl (eq_add_of_sub_eq' (by simpa [add_comm] using h1))
    · exact Or.inr (by rw [eq_add_of_sub_eq h1, add_comm (-r), sub_eq_add_neg])
  · change swapTwoNsmulFun φ s t 0 = 0
    refine swapTwoNsmulFun_of_notMem fun h0 ↦ ?_
    exact h0.1 (cayleyStepFun_zero_of_apply_zero hφ0 s)
  · intro g
    change 2 • (swapTwoNsmulFun φ s t g - g) = 0
    by_cases hg : g ∈ swapTwoNsmulSet φ s t
    · rw [swapTwoNsmulFun_of_mem hg, add_sub_cancel_left, ← mul_nsmul]
      simpa using h4s
    · rw [swapTwoNsmulFun_of_notMem hg, sub_self, smul_zero]

private lemma apply_add_two_nsmul_eq
    {G₁ : Type u₁} {G₂ : Type u₂} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    {φ : addCayley S₁ ≃g addCayley S₂} (hφ : IsChromaticIso S₁ S₂ φ) (hφ0 : φ 0 = 0)
    {s : G₁} (hs : s ∈ S₁) (hs4 : addOrderOf s = 4) (x : G₁) :
    φ (x + 2 • s) = φ x + φ (2 • s) := by
  have h0s := cayleyStepFun_zero_of_apply_zero hφ0 s
  have hord_φs : addOrderOf (φ s) = 4 := by
    rw [← h0s, hφ.addOrderOf_cayleyStepFun hS₁ hS₂ 0 hs, hs4]
  have h4φs : 4 • φ s = 0 := by rw [← hord_φs]; exact addOrderOf_nsmul_eq_zero (φ s)
  have h2neg : (2 : ℤ) • (-φ s) = (2 : ℤ) • φ s := by
    rw [smul_neg]
    have h2 : (2 : ℤ) • φ s = 2 • φ s := by rw [two_zsmul, two_nsmul]
    rw [h2, neg_eq_iff_add_eq_zero, ← add_nsmul]
    exact h4φs
  have hstep_pm : (2 : ℤ) • cayleyStepFun φ x s = (2 : ℤ) • φ s := by
    rcases hφ.cayleyStepFun_mem_pm 0 x s hs with h | h
    · rw [h, h0s]
    · rw [h, h0s, h2neg]
  have hx := hφ.apply_add_zsmul hS₁ hS₂ x hs 2
  have h0 := hφ.apply_add_zsmul hS₁ hS₂ 0 hs 2
  rw [zero_add, hφ0, zero_add, h0s] at h0
  rw [two_nsmul, ← two_zsmul, hx, hstep_pm, ← h0]

private lemma step1_to_3
    {G₁ : Type u₁} {G₂ : Type u₂} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    (hc₁ : (addCayley S₁).Connected)
    {φ : addCayley S₁ ≃g addCayley S₂} (hφ : IsChromaticIso S₁ S₂ φ) (hφ0 : φ 0 = 0)
    {s : G₁} (hs : s ∈ S₁) (hs_not : s ∉ goodSet S₁ φ) :
    ∃ α : addCayley S₁ ≃g addCayley S₁,
      IsColourPreservingAut S₁ α ∧ α 0 = 0 ∧ (∀ g : G₁, 2 • (α g - g) = 0) ∧
      goodSet S₁ φ ⊆ goodSet S₁ (α.trans φ) ∧
      agreeSet φ s ⊂ agreeSet (α.trans φ) s := by
  obtain ⟨h, t, ht, hnh, _, hs4, _, h2st, hneq_t⟩ :=
    exists_witness_of_not_mem_goodSet hS₁ hS₂ hc₁ hφ hφ0 hs hs_not
  let α := swapTwoNsmulIso hS₁ hS₂ hφ hs ht hs4 h2st
  obtain ⟨hα_col, hα0, hα2, hα_eq⟩ :=
    swapTwoNsmulIso_props hS₁ hS₂ hφ hφ0 hs ht hs4 h2st
  have h0s := cayleyStepFun_zero_of_apply_zero hφ0 s
  have h_not_V_of_step : ∀ x : G₁, cayleyStepFun φ x s = φ s →
      x ∉ swapTwoNsmulSet φ s t := fun x hxs hV ↦ hV.1 hxs
  have hα_s : α s = s := by
    have hss : cayleyStepFun φ s s = φ s := by
      simpa using (hφ.cayleyStepFun_add_zsmul hS₁ hS₂ 0 hs 1).trans h0s
    rw [hα_eq s, swapTwoNsmulFun_of_notMem (h_not_V_of_step s hss)]
  have hgood_sub : goodSet S₁ φ ⊆ goodSet S₁ (α.trans φ) := by
    intro r ⟨hr, hgood_r⟩
    refine ⟨hr, fun g ↦ ?_⟩
    have hstep_s : ∀ x : G₁, cayleyStepFun φ (x + r) s = cayleyStepFun φ x s := by
      intro x
      by_contra hne
      have hne_r := (hφ.order_four_of_cayleyStepFun_add_ne hS₁ hS₂ hs hr hne).2.2.2.2.2.2
      exact hne_r ((hgood_r (x + s)).trans (hgood_r x).symm)
    have hstep_t : ∀ x : G₁, cayleyStepFun φ (x + r) t = cayleyStepFun φ x t := by
      intro x
      by_contra hne
      have hne_r := (hφ.order_four_of_cayleyStepFun_add_ne hS₁ hS₂ ht hr hne).2.2.2.2.2.2
      exact hne_r ((hgood_r (x + t)).trans (hgood_r x).symm)
    have hα_r : α r = r := by
      have h0r := hstep_s 0
      rw [zero_add, h0s] at h0r
      rw [hα_eq r, swapTwoNsmulFun_of_notMem (h_not_V_of_step r h0r)]
    have hV_iff : g + r ∈ swapTwoNsmulSet φ s t ↔ g ∈ swapTwoNsmulSet φ s t := by
      change (cayleyStepFun φ (g + r) s ≠ φ s ∧ cayleyStepFun φ (g + r) t ≠ φ t) ↔
        (cayleyStepFun φ g s ≠ φ s ∧ cayleyStepFun φ g t ≠ φ t)
      rw [hstep_s g, hstep_t g]
    have hadd_w : ∀ w : G₁, (w = 0 ∨ w = 2 • s) →
        ∀ x : G₁, φ (x + w) = φ x + φ w := by
      rintro w (rfl | rfl) x
      · simp [hφ0]
      · exact apply_add_two_nsmul_eq hS₁ hS₂ hφ hφ0 hs hs4 x
    have h_w : ∃ w : G₁, (w = 0 ∨ w = 2 • s) ∧ α g = g + w ∧ α (g + r) = g + r + w := by
      rw [hα_eq g, hα_eq (g + r)]
      by_cases hg : g ∈ swapTwoNsmulSet φ s t
      · exact ⟨2 • s, Or.inr rfl, swapTwoNsmulFun_of_mem hg,
          swapTwoNsmulFun_of_mem (hV_iff.mpr hg)⟩
      · exact ⟨0, Or.inl rfl, by rw [swapTwoNsmulFun_of_notMem hg, add_zero],
          by rw [swapTwoNsmulFun_of_notMem (mt hV_iff.mp hg), add_zero]⟩
    rcases h_w with ⟨w, hw, hαg, hαgr⟩
    rw [cayleyStepFun_eq_sub, RelIso.trans_apply, RelIso.trans_apply, RelIso.trans_apply,
      hαgr, hαg, hα_r, hadd_w w hw (g + r), hadd_w w hw g, add_sub_add_right_eq_sub]
    rw [← cayleyStepFun_eq_sub]
    exact hgood_r g
  have hagree_sub : agreeSet φ s ⊆ agreeSet (α.trans φ) s := by
    intro g hg
    have hg_eq : cayleyStepFun φ g s = φ s := hg
    have hgs_eq : cayleyStepFun φ (g + s) s = φ s := by
      simpa using (hφ.cayleyStepFun_add_zsmul hS₁ hS₂ g hs 1).trans hg_eq
    have hαg : α g = g := by
      rw [hα_eq g, swapTwoNsmulFun_of_notMem (h_not_V_of_step g hg_eq)]
    have hαgs : α (g + s) = g + s := by
      rw [hα_eq (g + s), swapTwoNsmulFun_of_notMem (h_not_V_of_step (g + s) hgs_eq)]
    change cayleyStepFun (α.trans φ) g s = (α.trans φ) s
    rw [cayleyStepFun_eq_sub, RelIso.trans_apply, RelIso.trans_apply, RelIso.trans_apply,
      hαgs, hαg, hα_s, ← cayleyStepFun_eq_sub]
    exact hg_eq
  have hord_φs : addOrderOf (φ s) = 4 := by
    rw [← h0s, hφ.addOrderOf_cayleyStepFun hS₁ hS₂ 0 hs, hs4]
  have h4φs : 4 • φ s = 0 := by rw [← hord_φs]; exact addOrderOf_nsmul_eq_zero (φ s)
  have hneg_φs_ne : -φ s ≠ φ s := by
    intro heq
    have h2 : 2 • φ s = 0 := by rw [two_nsmul]; exact neg_eq_iff_add_eq_zero.mp heq
    have hdvd : addOrderOf (φ s) ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2
    rw [hord_φs] at hdvd
    revert hdvd
    decide
  have hhs_step : cayleyStepFun φ h s = -φ s :=
    ((hφ.cayleyStepFun_mem_pm 0 h s hs).resolve_left (by rw [h0s]; exact hnh)).trans
      (by rw [h0s])
  have hhss_step : cayleyStepFun φ (h + s) s = -φ s := by
    simpa using (hφ.cayleyStepFun_add_zsmul hS₁ hS₂ h hs 1).trans hhs_step
  have h0t := cayleyStepFun_zero_of_apply_zero hφ0 t
  have hht_pm : cayleyStepFun φ h t = φ t ∨ cayleyStepFun φ h t = -φ t := by
    have hpm := hφ.cayleyStepFun_mem_pm 0 h t ht
    rwa [h0t] at hpm
  have hhst_eq : cayleyStepFun φ (h + s) t = -cayleyStepFun φ h t :=
    (hφ.cayleyStepFun_mem_pm h (h + s) t ht).resolve_left hneq_t
  have hh_in_new : h ∈ agreeSet (α.trans φ) s := by
    change cayleyStepFun (α.trans φ) h s = (α.trans φ) s
    rw [cayleyStepFun_eq_sub, RelIso.trans_apply, RelIso.trans_apply, RelIso.trans_apply, hα_s]
    by_cases hht : cayleyStepFun φ h t = φ t
    · have hh_not_V : h ∉ swapTwoNsmulSet φ s t := fun hV ↦ hV.2 hht
      have hhs_in_V : h + s ∈ swapTwoNsmulSet φ s t := ⟨hhss_step ▸ hneg_φs_ne, hht ▸ hneq_t⟩
      have hαh : α h = h := by rw [hα_eq h, swapTwoNsmulFun_of_notMem hh_not_V]
      have hαhs : α (h + s) = h + (3 : ℤ) • s := by
        rw [hα_eq (h + s), swapTwoNsmulFun_of_mem hhs_in_V, add_assoc]
        congr 1
        change s + 2 • s = ((3 : ℕ) : ℤ) • s
        rw [natCast_zsmul, two_nsmul, three_nsmul]
      rw [hαhs, hαh, hφ.apply_add_zsmul hS₁ hS₂ h hs 3, add_sub_cancel_left, hhs_step, smul_neg]
      have h13 : φ s + 3 • φ s = 0 := by rw [add_comm, ← succ_nsmul]; exact h4φs
      change -(((3 : ℕ) : ℤ) • φ s) = φ s
      rw [natCast_zsmul]
      exact (eq_neg_of_add_eq_zero_left h13).symm
    · have hht_neg : cayleyStepFun φ h t = -φ t := hht_pm.resolve_left hht
      have hh_in_V : h ∈ swapTwoNsmulSet φ s t := ⟨hnh, hht⟩
      have hhs_not_V : h + s ∉ swapTwoNsmulSet φ s t := fun hV ↦ hV.2 (by
        rw [hhst_eq, hht_neg, neg_neg])
      have hαh : α h = h + (2 : ℤ) • s := by
        rw [hα_eq h, swapTwoNsmulFun_of_mem hh_in_V, two_zsmul, two_nsmul]
      have hαhs : α (h + s) = h + (1 : ℤ) • s := by
        rw [hα_eq (h + s), swapTwoNsmulFun_of_notMem hhs_not_V, one_zsmul]
      rw [hαhs, hαh, hφ.apply_add_zsmul hS₁ hS₂ h hs 1, hφ.apply_add_zsmul hS₁ hS₂ h hs 2,
        one_zsmul, two_zsmul, hhs_step, add_sub_add_left_eq_sub, sub_add_eq_sub_sub, sub_self,
        zero_sub, neg_neg]
  exact ⟨α, hα_col, hα0, hα2, hgood_sub,
    Set.ssubset_iff_exists.mpr ⟨hagree_sub, h, hh_in_new, hnh⟩⟩

private lemma finite_quotient_closure_abelianCayleyTSet
    {G₁ : Type u₁} [AddCommGroup G₁] {S₁ : Set G₁}
    (hfin : S₁.Finite) (hc₁ : (addCayley S₁).Connected) (c : G₁) :
    Finite (G₁ ⧸ AddSubgroup.closure (abelianCayleyTSet S₁ c)) := by
  classical
  let H := AddSubgroup.closure (abelianCayleyTSet S₁ c)
  let F : Finset G₁ := hfin.toFinset
  have hgen : AddSubgroup.closure S₁ = ⊤ := addCayley_connected_iff.mp hc₁
  have h2q : ∀ g : G₁, (g : G₁ ⧸ H) + (g : G₁ ⧸ H) = 0 := by
    intro g
    have hg : 2 • g ∈ H := two_nsmul_mem_closure_abelianCayleyTSet_of_closure_eq_top hgen c g
    rw [← QuotientAddGroup.mk_add, ← two_nsmul]
    exact (QuotientAddGroup.eq_zero_iff (2 • g)).mpr hg
  have hneg_q : ∀ g : G₁, ((-g : G₁) : G₁ ⧸ H) = (g : G₁ ⧸ H) := by
    intro g
    rw [QuotientAddGroup.mk_neg]
    exact neg_eq_iff_add_eq_zero.mpr (h2q g)
  let f : (F → Bool) → (G₁ ⧸ H) := fun v ↦ ∑ x : F, if v x then (x.1 : G₁ ⧸ H) else 0
  have f_xor : ∀ v₁ v₂ : F → Bool, f (fun x ↦ xor (v₁ x) (v₂ x)) = f v₁ + f v₂ := by
    intro v₁ v₂
    dsimp only [f]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h1 : v₁ x = true <;> by_cases h2 : v₂ x = true <;> simp [h1, h2, h2q x.1]
  have hf_surj : Function.Surjective f := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H g =>
      have hg : g ∈ AddSubgroup.closure S₁ := hgen ▸ AddSubgroup.mem_top g
      induction hg using AddSubgroup.closure_induction with
      | mem x hx =>
        have hxF : x ∈ F := hfin.mem_toFinset.mpr hx
        let x' : F := ⟨x, hxF⟩
        refine ⟨fun y ↦ decide (y = x'), ?_⟩
        dsimp only [f]
        simp only [decide_eq_true_eq]
        rw [Finset.sum_ite_eq' Finset.univ x' (fun y : F ↦ (y.1 : G₁ ⧸ H))]
        simp [x']
      | zero =>
        exact ⟨fun _ ↦ false, by simp [f]⟩
      | add a b _ _ iha ihb =>
        rcases iha with ⟨v₁, hv₁⟩
        rcases ihb with ⟨v₂, hv₂⟩
        refine ⟨fun y ↦ xor (v₁ y) (v₂ y), ?_⟩
        rw [f_xor, hv₁, hv₂, QuotientAddGroup.mk_add]
      | neg a _ iha =>
        rcases iha with ⟨v₁, hv₁⟩
        exact ⟨v₁, by rw [hv₁, ← hneg_q a]⟩
  exact Finite.of_surjective f hf_surj

private lemma step4_fix_one
    {G₁ : Type u₁} {G₂ : Type u₂} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    (hfin : S₁.Finite) (hc₁ : (addCayley S₁).Connected)
    {s : G₁} (hs : s ∈ S₁)
    (φ' : addCayley S₁ ≃g addCayley S₂) (hφ' : IsChromaticIso S₁ S₂ φ') (hφ'0 : φ' 0 = 0) :
    ∃ α : addCayley S₁ ≃g addCayley S₁,
      IsColourPreservingAut S₁ α ∧ α 0 = 0 ∧ (∀ g : G₁, 2 • (α g - g) = 0) ∧
      goodSet S₁ φ' ⊆ goodSet S₁ (α.trans φ') ∧
      s ∈ goodSet S₁ (α.trans φ') := by
  classical
  let H := AddSubgroup.closure (abelianCayleyTSet S₁ (2 • s))
  let _ : Finite (G₁ ⧸ H) := finite_quotient_closure_abelianCayleyTSet hfin hc₁ (2 • s)
  let _ : Fintype (G₁ ⧸ H) := Fintype.ofFinite (G₁ ⧸ H)
  let imgFinset (ψ : addCayley S₁ ≃g addCayley S₂) : Finset (G₁ ⧸ H) :=
    Finset.univ.filter fun q : G₁ ⧸ H ↦ ∃ g ∈ agreeSet ψ s, (g : G₁ ⧸ H) = q
  have h_inv : ∀ (ψ : addCayley S₁ ≃g addCayley S₂), IsChromaticIso S₁ S₂ ψ →
      ∀ g₁ g₂ : G₁, (g₁ : G₁ ⧸ H) = (g₂ : G₁ ⧸ H) →
        (g₁ ∈ agreeSet ψ s ↔ g₂ ∈ agreeSet ψ s) := by
    intro ψ hψ g₁ g₂ hq
    have hdiff : -g₁ + g₂ ∈ H := QuotientAddGroup.eq.mp hq
    have hstep := hψ.cayleyStepFun_add_of_mem_closure_abelianCayleyTSet hS₁ hS₂ g₁ hs hdiff
    rw [add_neg_cancel_left] at hstep
    simp only [agreeSet, Set.mem_ofPred_eq, hstep]
  have h_main : ∀ n : ℕ, ∀ (ψ : addCayley S₁ ≃g addCayley S₂),
      IsChromaticIso S₁ S₂ ψ → ψ 0 = 0 →
      Nat.card (G₁ ⧸ H) - (imgFinset ψ).card = n →
      ∃ α : addCayley S₁ ≃g addCayley S₁,
        IsColourPreservingAut S₁ α ∧ α 0 = 0 ∧ (∀ g : G₁, 2 • (α g - g) = 0) ∧
        goodSet S₁ ψ ⊆ goodSet S₁ (α.trans ψ) ∧
        s ∈ goodSet S₁ (α.trans ψ) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro ψ hψ hψ0 hn
      by_cases hs_good : s ∈ goodSet S₁ ψ
      · exact ⟨Iso.refl, isColourPreservingAut_refl S₁, rfl, fun _ ↦ by simp,
          Set.Subset.rfl, hs_good⟩
      · obtain ⟨α₁, hα₁_col, hα₁0, hα₁2, hgood₁, hagree₁⟩ :=
          step1_to_3 hS₁ hS₂ hc₁ hψ hψ0 hs hs_good
        let ψ₁ : addCayley S₁ ≃g addCayley S₂ := α₁.trans ψ
        have hψ₁ : IsChromaticIso S₁ S₂ ψ₁ := hψ.comp hα₁_col.isChromaticIso
        have hψ₁0 : ψ₁ 0 = 0 := by simp [ψ₁, RelIso.trans_apply, hα₁0, hψ0]
        obtain ⟨hsub_ag, g₀, hg₀_in, hg₀_not⟩ := Set.ssubset_iff_exists.mp hagree₁
        have hss : imgFinset ψ ⊂ imgFinset ψ₁ := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨(g₀ : G₁ ⧸ H), ?_, ?_⟩
            · simp only [imgFinset, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨g₀, hg₀_in, rfl⟩
            · simp only [imgFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
                not_and]
              intro g₁ hg₁ hq
              exact hg₀_not ((h_inv ψ hψ g₁ g₀ hq).mp hg₁)
          · intro q hq
            simp only [imgFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
            rcases hq with ⟨g, hg, rfl⟩
            exact ⟨g, hsub_ag hg, rfl⟩
        have hcard_lt : (imgFinset ψ).card < (imgFinset ψ₁).card := Finset.card_lt_card hss
        have hcard_le : (imgFinset ψ₁).card ≤ Nat.card (G₁ ⧸ H) := by
          rw [← Fintype.card_eq_nat_card]
          exact Finset.card_le_univ (imgFinset ψ₁)
        have hm_lt : Nat.card (G₁ ⧸ H) - (imgFinset ψ₁).card < n := by omega
        obtain ⟨α₂, hα₂_col, hα₂0, hα₂2, hgood₂, hs_good₂⟩ :=
          ih _ hm_lt ψ₁ hψ₁ hψ₁0 rfl
        refine ⟨α₂.trans α₁, hα₁_col.comp hα₂_col, ?_, ?_, hgood₁.trans hgood₂, hs_good₂⟩
        · simp [RelIso.trans_apply, hα₂0, hα₁0]
        · intro g
          have hsplit : α₁ (α₂ g) - g = (α₁ (α₂ g) - α₂ g) + (α₂ g - g) :=
            (sub_add_sub_cancel (α₁ (α₂ g)) (α₂ g) g).symm
          rw [RelIso.trans_apply, hsplit, nsmul_add, hα₁2 (α₂ g), hα₂2 g, add_zero]
  exact h_main _ φ' hφ' hφ'0 rfl

private lemma step4_fix_list
    {G₁ : Type u₁} {G₂ : Type u₂} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    (hfin : S₁.Finite) (hc₁ : (addCayley S₁).Connected) (L : List G₁) :
    ∀ (φ' : addCayley S₁ ≃g addCayley S₂),
      IsChromaticIso S₁ S₂ φ' → φ' 0 = 0 → (∀ s ∈ L, s ∈ S₁) →
      ∃ α : addCayley S₁ ≃g addCayley S₁,
        IsColourPreservingAut S₁ α ∧ α 0 = 0 ∧ (∀ g : G₁, 2 • (α g - g) = 0) ∧
        goodSet S₁ φ' ⊆ goodSet S₁ (α.trans φ') ∧
        ∀ s ∈ L, s ∈ goodSet S₁ (α.trans φ') := by
  induction L with
  | nil =>
    intro φ' _ _ _
    exact ⟨Iso.refl, isColourPreservingAut_refl S₁, rfl, fun _ ↦ by simp,
      Set.Subset.rfl, fun _ h ↦ by simp at h⟩
  | cons s rest ih =>
    intro φ' hφ' hφ'0 hL
    have hs : s ∈ S₁ := hL s (by simp)
    have hrest : ∀ r ∈ rest, r ∈ S₁ := fun r hr ↦ hL r (by simp [hr])
    obtain ⟨α₁, hα₁_col, hα₁0, hα₁2, hgood₁, hs_good⟩ :=
      step4_fix_one hS₁ hS₂ hfin hc₁ hs φ' hφ' hφ'0
    let φ₁ : addCayley S₁ ≃g addCayley S₂ := α₁.trans φ'
    have hφ₁ : IsChromaticIso S₁ S₂ φ₁ := hφ'.comp hα₁_col.isChromaticIso
    have hφ₁0 : φ₁ 0 = 0 := by simp [φ₁, RelIso.trans_apply, hα₁0, hφ'0]
    obtain ⟨α₂, hα₂_col, hα₂0, hα₂2, hgood₂, hrest_good⟩ := ih φ₁ hφ₁ hφ₁0 hrest
    refine ⟨α₂.trans α₁, hα₁_col.comp hα₂_col, ?_, ?_, hgood₁.trans hgood₂, ?_⟩
    · simp [RelIso.trans_apply, hα₂0, hα₁0]
    · intro g
      have hsplit : α₁ (α₂ g) - g = (α₁ (α₂ g) - α₂ g) + (α₂ g - g) :=
        (sub_add_sub_cancel (α₁ (α₂ g)) (α₂ g) g).symm
      rw [RelIso.trans_apply, hsplit, nsmul_add, hα₁2 (α₂ g), hα₂2 g, add_zero]
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr_rest
      · exact hgood₂ hs_good
      · exact hrest_good r hr_rest

private lemma chromIso_fixZero_orderTwo_of_finite
    {G₁ : Type u₁} {G₂ : Type u₂} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    (hfin : S₁.Finite) (hc₁ : (addCayley S₁).Connected)
    (φ : addCayley S₁ ≃g addCayley S₂) (hφ : IsChromaticIso S₁ S₂ φ) (hφ0 : φ 0 = 0) :
    ∃ (α : addCayley S₁ ≃g addCayley S₁) (τ : G₁ ≃+ G₂),
      IsColourPreservingAut S₁ α ∧ α 0 = 0 ∧ (∀ g : G₁, 2 • (α g - g) = 0) ∧
      ∀ x : G₁, φ x = τ (α x) := by
  let L : List G₁ := hfin.toFinset.toList
  have hL : ∀ s ∈ L, s ∈ S₁ := fun s hs ↦
    hfin.mem_toFinset.mp (Finset.mem_toList.mp hs)
  obtain ⟨α₀, hα₀_col, hα₀0, hα₀2, _, hgood⟩ :=
    step4_fix_list hS₁ hS₂ hfin hc₁ L φ hφ hφ0 hL
  have hconst : ∀ g h : G₁, ∀ s ∈ S₁,
      cayleyStepFun (α₀.trans φ) g s = cayleyStepFun (α₀.trans φ) h s := by
    intro g h s hs
    have hsL : s ∈ L := Finset.mem_toList.mpr (hfin.mem_toFinset.mpr hs)
    have hsg := hgood s hsL
    exact (hsg.2 g).trans (hsg.2 h).symm
  have haff : IsAffineBijection (α₀.trans φ) :=
    (isAffineBijection_iff_cayleyStepFun_const hc₁ (α₀.trans φ)).mpr hconst
  obtain ⟨τ, b, hτ⟩ := isAffineBijection_iff.mp haff
  have hb : b = 0 := by
    have h0 : (α₀.trans φ) 0 = τ 0 + b := hτ 0
    rw [RelIso.trans_apply, hα₀0, hφ0, map_zero, zero_add] at h0
    exact h0.symm
  refine ⟨α₀.symm, τ, IsColourPreservingAut.symm hS₁ hα₀_col,
    α₀.symm_apply_eq.mpr hα₀0.symm, ?_, ?_⟩
  · intro g
    have h2 := hα₀2 (α₀.symm g)
    rw [α₀.apply_symm_apply] at h2
    have hneg : α₀.symm g - g = -(g - α₀.symm g) := (neg_sub g (α₀.symm g)).symm
    rw [hneg, smul_neg, h2, neg_zero]
  · intro x
    have hx := hτ (α₀.symm x)
    rw [RelIso.trans_apply, α₀.apply_symm_apply, hb, add_zero] at hx
    exact hx

/-- Finite-generating-set case of the chromatic-isomorphism decomposition: if $S_1$ is finite
and $\mathrm{Cay}(G_1; S_1)$ is connected, then every chromatic isomorphism
$\varphi \colon \mathrm{Cay}(G_1; S_1) \simeq_g \mathrm{Cay}(G_2; S_2)$ factors as
$\varphi = \tau \circ \alpha$ for a colour-preserving automorphism $\alpha$ of
$\mathrm{Cay}(G_1; S_1)$ and a group isomorphism $\tau \colon G_1 \simeq_+ G_2$. -/
theorem IsChromaticIso.exists_isColourPreservingAut_addEquiv_of_finite
    {G₁ : Type u₁} {G₂ : Type u₂} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    (hfin : S₁.Finite) (hc₁ : (addCayley S₁).Connected)
    (φ : addCayley S₁ ≃g addCayley S₂) (hφ : IsChromaticIso S₁ S₂ φ) :
    ∃ (α : addCayley S₁ ≃g addCayley S₁) (τ : G₁ ≃+ G₂),
      IsColourPreservingAut S₁ α ∧ ∀ x : G₁, φ x = τ (α x) := by
  let φ₀ : addCayley S₁ ≃g addCayley S₂ := φ.trans (addLeftCayleyIso S₂ (-φ 0))
  have hφ₀_chrom : IsChromaticIso S₁ S₂ φ₀ :=
    (isColourPreservingAut_addLeft S₂ (-φ 0)).isChromaticIso.comp hφ
  have hφ₀0 : φ₀ 0 = 0 := by simp [φ₀]
  obtain ⟨α, τ, hα, _, _, hφ₀_eq⟩ :=
    chromIso_fixZero_orderTwo_of_finite hS₁ hS₂ hfin hc₁ φ₀ hφ₀_chrom hφ₀0
  refine ⟨α.trans (addLeftCayleyIso S₁ (τ.symm (φ 0))), τ,
    (isColourPreservingAut_addLeft S₁ (τ.symm (φ 0))).comp hα, fun x ↦ ?_⟩
  simp only [RelIso.trans_apply, addLeftCayleyIso_apply, map_add, τ.apply_symm_apply]
  rw [← hφ₀_eq x]
  simp [φ₀]

end FiniteChromIso

section MainTheorems

universe u₁ u₂

/-- Every chromatic isomorphism between connected abelian Cayley graphs factors as the composition
of a colour-preserving automorphism of the domain graph and a group isomorphism. -/
theorem IsChromaticIso.exists_isColourPreservingAut_addEquiv
    {G₁ : Type u₁} {G₂ : Type u₂} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂}
    (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    (hc₁ : (addCayley S₁).Connected) (hc₂ : (addCayley S₂).Connected)
    (φ : addCayley S₁ ≃g addCayley S₂) (hφ : IsChromaticIso S₁ S₂ φ) :
    ∃ (α : addCayley S₁ ≃g addCayley S₁) (τ : G₁ ≃+ G₂),
      IsColourPreservingAut S₁ α ∧ ∀ x : G₁, φ x = τ (α x) :=
  exists_isColourPreservingAut_addEquiv_of_finite_imp hS₁ hS₂ hc₁ hc₂
    (fun hF₁ hF₂ hF₁_fin hcF₁ _ φ' hφ' ↦
      IsChromaticIso.exists_isColourPreservingAut_addEquiv_of_finite
        hF₁ hF₂ hF₁_fin hcF₁ φ' hφ')
    φ hφ

/-- Reverse-order factorization of a chromatic isomorphism between connected abelian Cayley graphs:
$\varphi = \alpha' \circ \tau'$ where $\tau' \colon G_1 \simeq_+ G_2$ satisfies
$\tau'(S_1) = S_2$ and $\alpha'$ is a colour-preserving automorphism of
$\mathrm{Cay}(G_2; S_2)$. -/
theorem IsChromaticIso.exists_addEquiv_isColourPreservingAut
    {G₁ : Type u₁} {G₂ : Type u₂} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂}
    (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    (hc₁ : (addCayley S₁).Connected) (hc₂ : (addCayley S₂).Connected)
    (φ : addCayley S₁ ≃g addCayley S₂) (hφ : IsChromaticIso S₁ S₂ φ) :
    ∃ (α' : addCayley S₂ ≃g addCayley S₂) (τ' : G₁ ≃+ G₂),
      IsColourPreservingAut S₂ α' ∧ τ' '' S₁ = S₂ ∧ ∀ x : G₁, φ x = α' (τ' x) := by
  obtain ⟨α₀, σ, hα₀, h_eq⟩ :=
    IsChromaticIso.exists_isColourPreservingAut_addEquiv hS₂ hS₁ hc₂ hc₁ φ.symm (hφ.symm hS₁)
  let α' : addCayley S₂ ≃g addCayley S₂ := α₀.symm
  let τ' : G₁ ≃+ G₂ := σ.symm
  have hτ'_eq : ∀ x : G₁, τ' x = α₀ (φ x) := by
    intro x
    have hx := h_eq (φ x)
    rw [φ.symm_apply_apply] at hx
    exact σ.symm_apply_eq.mpr hx
  have h_img : τ' '' S₁ = S₂ := by
    have h0 := hφ.zero_mem_iff
    have hmem_iff : ∀ x : G₁, x ∈ S₁ ↔ τ' x ∈ S₂ := by
      intro x
      by_cases hx0 : x = 0
      · subst hx0; simpa using h0
      · have hτx0 : τ' x ≠ 0 := fun h ↦ hx0 (τ'.injective (by simpa using h))
        let ψ : addCayley S₁ ≃g addCayley S₂ := φ.trans α₀
        have hψ0 : ψ 0 = 0 := by simp [ψ, RelIso.trans_apply, ← hτ'_eq 0]
        have hψx : ψ x = τ' x := by simp [ψ, RelIso.trans_apply, hτ'_eq x]
        calc
          x ∈ S₁ ↔ (addCayley S₁).Adj 0 x := by
            rw [addCayley_adj_of_neg_eq hS₁]
            simp [Ne.symm hx0]
          _ ↔ (addCayley S₂).Adj (ψ 0) (ψ x) := ψ.map_rel_iff.symm
          _ ↔ (addCayley S₂).Adj 0 (τ' x) := by rw [hψ0, hψx]
          _ ↔ τ' x ∈ S₂ := by
            rw [addCayley_adj_of_neg_eq hS₂]
            simp [Ne.symm hτx0]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hmem_iff x).mp hx
    · intro hy
      refine ⟨τ'.symm y, (hmem_iff (τ'.symm y)).mpr ?_, τ'.apply_symm_apply y⟩
      simpa using hy
  refine ⟨α', τ', IsColourPreservingAut.symm hS₂ hα₀, h_img, fun x ↦ ?_⟩
  rw [hτ'_eq x]
  exact (α₀.symm_apply_apply (φ x)).symm

/-- Every colour-preserving automorphism $\varphi$ of a connected symmetric abelian Cayley graph
factors as $\varphi = \tau \circ \alpha$, where $\tau$ is an affine colour-preserving automorphism
and $\alpha$ is a colour-preserving automorphism fixing $0$ with $2(\alpha(g) - g) = 0$ and
`addOrderOf (α g - g) ≤ 2` for all $g$. -/
theorem IsColourPreservingAut.exists_affine_comp_orderTwo
    {G : Type u₁} [AddCommGroup G] {S : Set G}
    (hS : -S = S) (hc : (addCayley S).Connected)
    {φ : addCayley S ≃g addCayley S} (hφ : IsColourPreservingAut S φ) :
    ∃ (α τ : addCayley S ≃g addCayley S),
      IsColourPreservingAut S α ∧ α 0 = 0 ∧
      (∀ g : G, 2 • (α g - g) = 0 ∧ addOrderOf (α g - g) ≤ 2) ∧
      IsColourPreservingAut S τ ∧ IsAffineBijection τ ∧
      ∀ x : G, φ x = τ (α x) := by
  obtain ⟨α, τ, hα, hα0, hα2, hτ_col, hτ_aff, hcomp⟩ :=
    colourPreservingAut_orderTwo_of_finite hS hc
      (fun hF hF_fin hcF φ' hφ' hφ'0 ↦ by
        obtain ⟨α', τ', hα', hα'0, hα'2, hcomp'⟩ :=
          chromIso_fixZero_orderTwo_of_finite hF hF hF_fin hcF φ' hφ'.isChromaticIso hφ'0
        exact ⟨α', τ', hα', hα'0, hα'2, isAffineBijection_addEquiv τ', hcomp'⟩)
      φ hφ
  refine ⟨α, τ, hα, hα0, fun g ↦ ⟨hα2 g, ?_⟩, hτ_col, hτ_aff, hcomp⟩
  exact Nat.le_of_dvd (by decide) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hα2 g))

/-- A colour-preserving automorphism $\alpha$ fixing $0$ whose displacements $\alpha(g) - g$
satisfy $2(\alpha(g) - g) = 0$ fixes every generator $s \in S$ of additive order $\neq 4$. -/
theorem IsColourPreservingAut.fix_of_addOrderOf_ne_four
    {G : Type u₁} [AddCommGroup G] {S : Set G}
    {α : addCayley S ≃g addCayley S} (hα : IsColourPreservingAut S α)
    (hα0 : α 0 = 0) (hα2 : ∀ g : G, 2 • (α g - g) = 0)
    {s : G} (hs : s ∈ S) (hord : addOrderOf s ≠ 4) :
    α s = s := by
  have hstep := (isColourPreservingAut_iff.mp hα) 0 s hs
  rw [zero_add, hα0, zero_add, zero_sub] at hstep
  rcases hstep with h1 | h1
  · exact h1
  · by_cases hs2 : 2 • s = 0
    · have hneg : -s = s := neg_eq_iff_add_eq_zero.mpr (by simpa [two_nsmul] using hs2)
      exact h1.trans hneg
    · exfalso
      have h2_neg : 2 • (α s - s) = 0 := hα2 s
      rw [h1, sub_eq_add_neg, ← two_nsmul] at h2_neg
      have h4s : 4 • s = 0 := by
        rw [← mul_nsmul] at h2_neg
        have h4 : 2 * 2 = 4 := rfl
        rw [h4, smul_neg, neg_eq_zero] at h2_neg
        exact h2_neg
      have hdvd4 : addOrderOf s ∣ 4 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h4s
      have hndvd2 : ¬ addOrderOf s ∣ 2 := fun h ↦
        hs2 (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
      have hpos : 0 < addOrderOf s := Nat.pos_of_dvd_of_pos hdvd4 (by decide)
      have hle4 : addOrderOf s ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
      have hcases : addOrderOf s = 1 ∨ addOrderOf s = 2 ∨
          addOrderOf s = 3 ∨ addOrderOf s = 4 := by omega
      rcases hcases with h | h | h | h
      · rw [h] at hndvd2; exact absurd (one_dvd 2) hndvd2
      · rw [h] at hndvd2; exact absurd dvd_rfl hndvd2
      · rw [h] at hdvd4; revert hdvd4; decide
      · exact hord h

/-- Variant of `SimpleGraph.IsColourPreservingAut.fix_of_addOrderOf_ne_four` assuming directly
that each displacement $\alpha(g) - g$ has finite additive order at most $2$. -/
theorem IsColourPreservingAut.fix_of_addOrderOf_ne_four_of_le_two
    {G : Type u₁} [AddCommGroup G] {S : Set G}
    {α : addCayley S ≃g addCayley S} (hα : IsColourPreservingAut S α)
    (hα0 : α 0 = 0)
    (hα2 : ∀ g : G, addOrderOf (α g - g) ≤ 2 ∧ IsOfFinAddOrder (α g - g))
    {s : G} (hs : s ∈ S) (hord : addOrderOf s ≠ 4) :
    α s = s := by
  refine hα.fix_of_addOrderOf_ne_four hα0 (fun g ↦ ?_) hs hord
  obtain ⟨hle, hfin⟩ := hα2 g
  have hpos : 0 < addOrderOf (α g - g) := addOrderOf_pos_iff.mpr hfin
  have hcases : addOrderOf (α g - g) = 1 ∨ addOrderOf (α g - g) = 2 := by omega
  rcases hcases with h1 | h2
  · have h1' := addOrderOf_nsmul_eq_zero (α g - g)
    rw [h1, one_nsmul] at h1'
    simp [h1']
  · have h2' := addOrderOf_nsmul_eq_zero (α g - g)
    rwa [h2] at h2'

/-- If there is a chromatic isomorphism from a connected symmetric abelian Cayley graph of $G_1$
to a symmetric abelian Cayley graph of $G_2$, then $G_1$ and $G_2$ are isomorphic as additive
groups. -/
theorem nonempty_addEquiv_of_isChromaticIso
    {G₁ : Type u₁} {G₂ : Type u₂} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    (hc₁ : (addCayley S₁).Connected)
    (φ : addCayley S₁ ≃g addCayley S₂) (hφ : IsChromaticIso S₁ S₂ φ) :
    Nonempty (G₁ ≃+ G₂) := by
  have hc₂ : (addCayley S₂).Connected := (SimpleGraph.Iso.connected_iff φ).mp hc₁
  obtain ⟨_, τ, _, _⟩ :=
    IsChromaticIso.exists_isColourPreservingAut_addEquiv hS₁ hS₂ hc₁ hc₂ φ hφ
  exact ⟨τ⟩

end MainTheorems

end Papers.arxiv_2609_09563
