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

import Mathlib.Data.ZMod.QuotientGroup

/-!
# Preliminaries for Chromatic Isomorphisms and CCA Abelian Cayley Graphs

This module establishes the foundational step-function, affine-fixed-point, index-two complement,
and order-four local rigidity lemmas for chromatic isomorphisms and colour-preserving automorphisms
of Cayley graphs:

* **Step-map characterizations**: `SimpleGraph.isAffineBijection_iff_cayleyStepFun_const`,
  `SimpleGraph.isAffineBijection_iff_stepEquiv_const`,
  `SimpleGraph.isColourPreservingAut_iff_cayleyStepFun`,
  `SimpleGraph.IsChromaticIso.cayleyStepFun_mem_pm`,
  `SimpleGraph.isWeakChromaticIso_iff_cayleyStepFun`,
  `SimpleGraph.isChromaticIso_iff_cayleyStepFun`,
  `SimpleGraph.isChromaticIso_self_iff_cayleyStepFun_of_finite`,
  `SimpleGraph.IsChromaticIso.addOrderOf_cayleyStepFun`,
  `SimpleGraph.IsChromaticIso.addOrderOf_stepEquiv`,
  `SimpleGraph.IsChromaticIso.cayleyStepFun_add_zsmul`,
  `SimpleGraph.IsChromaticIso.stepEquiv_add_zsmul`, and
  `SimpleGraph.IsChromaticIso.apply_add_zsmul`.
* **Fixed points and index-two complements**: `AddGroup.IsAffineBijection.fixedPoints_eq_coset`
  and `AddSubgroup.index_eq_two_of_compl_eq_coset`.
* **Order-four rigidity and $T(S, 2s)$-constancy**:
  `SimpleGraph.IsChromaticIso.order_four_of_cayleyStepFun_add_ne`,
  `SimpleGraph.IsChromaticIso.cayleyStepFun_add_of_mem_sup_zmultiples`, and
  `SimpleGraph.IsChromaticIso.cayleyStepFun_add_of_mem_closure_abelianCayleyTSet`.

## Main declarations

* `SimpleGraph.isAffineBijection_iff_cayleyStepFun_const`,
  `SimpleGraph.isAffineBijection_iff_stepEquiv_const`
* `SimpleGraph.isColourPreservingAut_iff_cayleyStepFun`
* `SimpleGraph.IsChromaticIso.cayleyStepFun_mem_pm`,
  `SimpleGraph.isWeakChromaticIso_iff_cayleyStepFun`,
  `SimpleGraph.isChromaticIso_iff_cayleyStepFun`,
  `SimpleGraph.isChromaticIso_self_iff_cayleyStepFun_of_finite`
* `SimpleGraph.IsChromaticIso.addOrderOf_cayleyStepFun`,
  `SimpleGraph.IsChromaticIso.addOrderOf_stepEquiv`,
  `SimpleGraph.IsChromaticIso.cayleyStepFun_add_zsmul`,
  `SimpleGraph.IsChromaticIso.stepEquiv_add_zsmul`,
  `SimpleGraph.IsChromaticIso.apply_add_zsmul`
* `AddGroup.IsAffineBijection.fixedPoints_eq_coset`
* `AddSubgroup.index_eq_two_of_compl_eq_coset`
* `SimpleGraph.IsChromaticIso.order_four_of_cayleyStepFun_add_ne`,
  `SimpleGraph.IsChromaticIso.cayleyStepFun_add_of_mem_sup_zmultiples`,
  `SimpleGraph.IsChromaticIso.cayleyStepFun_add_of_mem_closure_abelianCayleyTSet`

## Source correspondence

Corresponds to Section 2 (Lemma 2.2 `\label{pi}` with subitems `\label{pi-affineiff}`,
`\label{pi-presiff}`, `\label{pi-chromiff}`, `\label{pi-chrom-order}`, `\label{pi-chrom-coset}`,
`\label{pi-chrom-ks}`; Lemma 2.3 `\label{morehalfaffine}`; Lemma 2.4 `\label{complement}`) and
Section 3 (Lemma 3.1 `\label{EltsOrder4}` and the constancy of $\pi^\varphi_g(s)$ on
$\langle T(S, 2s) \rangle$) of Shirin Alimirzaei and Dave Witte Morris,
*Isomorphisms of abelian Cayley graphs with their natural edge-colouring* (`arXiv:2609.09563`).
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2609_09563

open SimpleGraph

section FixedPoints

/-- If an affine bijection $\varphi \colon G \to G$ has a nonempty set of fixed points, then its
fixed-point set is a left coset of a subgroup of $G$. -/
theorem IsAffineBijection.fixedPoints_eq_coset {G : Type*} [AddGroup G] {φ : G → G}
    (hφ : IsAffineBijection φ) (hne : {x : G | φ x = x}.Nonempty) :
    ∃ (F : AddSubgroup G) (h : G), {x : G | φ x = x} = h +ᵥ (F : Set G) := by
  rcases isAffineBijection_iff.mp hφ with ⟨τ, b, hφ_eq⟩
  rcases hne with ⟨h, hh⟩
  have hh_eq : τ h + b = h := by simpa [Set.mem_ofPred_eq, hφ_eq] using hh
  let F : AddSubgroup G :=
    { carrier := {x : G | -b + τ x + b = x}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ by
        have hx' : -b + τ x + b = x := hx
        have hy' : -b + τ y + b = y := hy
        change -b + τ (x + y) + b = x + y
        have hxy : (-b + τ x + b) + (-b + τ y + b) = -b + τ (x + y) + b := by
          simp only [map_add, add_assoc, add_neg_cancel_left]
        rw [← hxy, hx', hy']
      neg_mem' := fun {x} hx ↦ by
        have hx' : -b + τ x + b = x := hx
        change -b + τ (-x) + b = -x
        have hneg : -(-b + τ x + b) = -b + τ (-x) + b := by
          simp only [map_neg, neg_add_rev, neg_neg, add_assoc]
        rw [← hneg, hx'] }
  refine ⟨F, h, Set.ext fun x ↦ ?_⟩
  rw [mem_leftAddCoset_iff, SetLike.mem_coe]
  have hneg_tau : -τ h = b + -h := by
    have hneg_hb : -(τ h + b) = -h := congrArg Neg.neg hh_eq
    rw [neg_add_rev] at hneg_hb
    exact eq_add_of_neg_add_eq hneg_hb
  have hconj : -b + τ (-h + x) + b = -h + φ x := by
    rw [map_add, map_neg, hneg_tau, hφ_eq]
    simp only [add_assoc, neg_add_cancel_left]
  change φ x = x ↔ -b + τ (-h + x) + b = -h + x
  rw [hconj, add_left_cancel_iff]

end FixedPoints

/-- If the complement of a subgroup $H \le G$ is a left coset $h + K$ of a subgroup $K \le G$,
then $H$ has index $2$ in $G$ (both in $\mathbb{N}_\infty$ and `AddSubgroup.index`) and $H = K$. -/
theorem index_eq_two_of_compl_eq_coset {G : Type*} [AddGroup G] {H K : AddSubgroup G} {h : G}
    (hcompl : (H : Set G)ᶜ = h +ᵥ (K : Set G)) :
    ENat.card (G ⧸ H) = 2 ∧ H.index = 2 ∧ H = K := by
  have hh_notMem : h ∉ H := by
    have hmem : h ∈ (H : Set G)ᶜ := by
      rw [hcompl]
      simpa using mem_leftAddCoset h (K.zero_mem : (0 : G) ∈ (K : Set G))
    exact hmem
  have hK_le_H : K ≤ H := by
    intro k hk
    by_contra hkH
    have hk_coset : k ∈ h +ᵥ (K : Set G) := hcompl ▸ hkH
    have hnk : -h + k ∈ K := (mem_leftAddCoset_iff h).mp hk_coset
    have hneg_h : -h ∈ K := by
      simpa [add_assoc] using K.add_mem hnk (K.neg_mem hk)
    have hh_mem : h ∈ K := K.neg_mem_iff.mp hneg_h
    have hzero_coset : (0 : G) ∈ h +ᵥ (K : Set G) := by
      rw [leftAddCoset_mem_leftAddCoset K hh_mem]
      exact K.zero_mem
    have hzero_not : (0 : G) ∈ (H : Set G)ᶜ := hcompl.symm ▸ hzero_coset
    exact hzero_not H.zero_mem
  have hH_le_K : H ≤ K := by
    intro x hx
    have hhx_notMem : h + x ∉ H := by
      intro hhx
      exact hh_notMem (by simpa [add_assoc] using H.add_mem hhx (H.neg_mem hx))
    have hhx_coset : h + x ∈ h +ᵥ (K : Set G) := hcompl ▸ hhx_notMem
    simpa using (mem_leftAddCoset_iff h).mp hhx_coset
  have hHK : H = K := le_antisymm hH_le_K hK_le_H
  have hidx : H.index = 2 := by
    rw [AddSubgroup.index_eq_two_iff']
    refine ⟨-h, fun b ↦ ?_⟩
    by_cases hb : b ∈ H
    · refine Or.inr ⟨hb, fun hhb ↦ hh_notMem ?_⟩
      have hneg_h : -h ∈ H := by simpa [add_assoc] using H.add_mem hhb (H.neg_mem hb)
      exact H.neg_mem_iff.mp hneg_h
    · refine Or.inl ⟨?_, hb⟩
      have hb_coset : b ∈ h +ᵥ (K : Set G) := hcompl ▸ hb
      exact hK_le_H ((mem_leftAddCoset_iff h).mp hb_coset)
  have hfin : Finite (G ⧸ H) :=
    Nat.finite_of_card_ne_zero (by change H.index ≠ 0; rw [hidx]; decide)
  have henat : ENat.card (G ⧸ H) = 2 := by
    rw [ENat.card_eq_coe_natCard]
    change (H.index : ℕ∞) = 2
    rw [hidx]
    rfl
  exact ⟨henat, hidx, hHK⟩

section StepLemma

variable {G G₁ G₂ : Type*} [AddGroup G] [AddGroup G₁] [AddGroup G₂]

/-- An isomorphism $\varphi \colon \mathrm{Cay}(G_1; S_1) \simeq_g \mathrm{Cay}(G_2; S_2)$ with
connected domain is an affine bijection if and only if `cayleyStepFun φ g s` is independent of
$g \in G_1$ for all $s \in S_1$. -/
theorem isAffineBijection_iff_cayleyStepFun_const {S₁ : Set G₁} {S₂ : Set G₂}
    (hc₁ : (addCayley S₁).Connected) (φ : addCayley S₁ ≃g addCayley S₂) :
    IsAffineBijection φ ↔
      ∀ g h : G₁, ∀ s ∈ S₁, cayleyStepFun φ g s = cayleyStepFun φ h s := by
  constructor
  · intro hφ g h s _
    rcases isAffineBijection_iff.mp hφ with ⟨τ, b, hτ⟩
    rw [cayleyStepFun_def, cayleyStepFun_def, hτ (g + s), hτ g, hτ (h + s), hτ h,
      map_add, map_add]
    simp only [neg_add_rev, add_assoc, neg_add_cancel_left]
  · intro hconst
    let ψ : G₁ → G₂ := fun x ↦ -φ 0 + φ x
    let K : AddSubgroup G₁ :=
      { carrier := {x : G₁ | ∀ g : G₁, ψ (g + x) = ψ g + ψ x}
        zero_mem' := fun g ↦ by simp [ψ]
        add_mem' := fun {x y} hx hy g ↦ by
          have hxy : ψ (x + y) = ψ x + ψ y := by simpa [ψ] using hy x
          rw [← add_assoc, hy (g + x), hx g, add_assoc, hxy]
        neg_mem' := fun {x} hx g ↦ by
          have hgx : ψ g = ψ (g + -x) + ψ x := by simpa [add_assoc] using hx (g + -x)
          have hneg : ψ (-x) = -ψ x := by
            have h0 : (0 : G₂) = ψ (-x) + ψ x := by simpa [ψ] using hx (-x)
            exact eq_neg_of_add_eq_zero_left h0.symm
          rw [hneg]
          exact eq_add_neg_of_add_eq hgx.symm }
    have hS₁_le : S₁ ⊆ K := by
      intro s hs g
      have hstep : cayleyStepFun φ g s = cayleyStepFun φ 0 s := hconst g 0 s hs
      have h0s : cayleyStepFun φ 0 s = ψ s := by
        rw [cayleyStepFun_def, zero_add]
      calc
        ψ (g + s) = -φ 0 + (φ g + cayleyStepFun φ g s) := by rw [add_cayleyStepFun]
        _ = -φ 0 + (φ g + ψ s) := by rw [hstep, h0s]
        _ = ψ g + ψ s := by simp [ψ, add_assoc]
    have hK_top : K = ⊤ := by
      rw [eq_top_iff, ← addCayley_connected_iff.mp hc₁, AddSubgroup.closure_le]
      exact hS₁_le
    have hψ_add : ∀ x y : G₁, ψ (x + y) = ψ x + ψ y := by
      intro x y
      have hyK : y ∈ K := hK_top ▸ AddSubgroup.mem_top y
      exact hyK x
    let ψHom : G₁ →+ G₂ := AddMonoidHom.mk' ψ hψ_add
    have hψ_bij : Function.Bijective ψ := by
      have hfun : ψ = Equiv.addLeft (-φ 0) ∘ φ := rfl
      rw [hfun]
      exact (Equiv.addLeft (-φ 0)).bijective.comp φ.bijective
    let σ : G₁ ≃+ G₂ := AddEquiv.ofBijective ψHom hψ_bij
    let τ : G₁ ≃+ G₂ :=
      { toFun := fun x ↦ φ 0 + σ x - φ 0
        invFun := fun y ↦ σ.symm (-φ 0 + y + φ 0)
        left_inv := fun x ↦ by
          simp only [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, neg_add_cancel_left,
            AddEquiv.symm_apply_apply]
        right_inv := fun y ↦ by
          simp only [AddEquiv.apply_symm_apply, sub_eq_add_neg, add_assoc, add_neg_cancel_left,
            add_neg_cancel, add_zero]
        map_add' := fun x y ↦ by
          rw [map_add]
          simp only [sub_eq_add_neg, add_assoc, neg_add_cancel_left] }
    refine isAffineBijection_iff.mpr ⟨τ, φ 0, fun x ↦ ?_⟩
    change φ x = (φ 0 + ψ x - φ 0) + φ 0
    rw [sub_add_cancel]
    simp [ψ]

/-- Equivalently in terms of `cayleyStepEquiv`, an isomorphism
$\varphi \colon \mathrm{Cay}(G_1; S_1) \simeq_g \mathrm{Cay}(G_2; S_2)$ with connected domain is an
affine bijection if and only if `cayleyStepEquiv hS₁ hS₂ h0 φ g` is independent of $g \in G_1$. -/
theorem isAffineBijection_iff_stepEquiv_const {S₁ : Set G₁} {S₂ : Set G₂}
    (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂) (h0 : (0 : G₁) ∈ S₁ ↔ (0 : G₂) ∈ S₂)
    (hc₁ : (addCayley S₁).Connected) (φ : addCayley S₁ ≃g addCayley S₂) :
    IsAffineBijection φ ↔
      ∀ g h : G₁, cayleyStepEquiv hS₁ hS₂ h0 φ g = cayleyStepEquiv hS₁ hS₂ h0 φ h := by
  rw [isAffineBijection_iff_cayleyStepFun_const hc₁ φ]
  constructor
  · intro hconst g h
    ext s
    exact hconst g h s.1 s.2
  · intro heq g h s hs
    have hsub := congrArg (fun e : S₁ ≃ S₂ ↦ (e ⟨s, hs⟩ : G₂)) (heq g h)
    simpa [coe_cayleyStepEquiv] using hsub

/-- An automorphism $\varphi$ of $\mathrm{Cay}(G; S)$ is colour-preserving if and only if
`cayleyStepFun φ g s ∈ {s, -s}` for all $g \in G$ and $s \in S$. -/
theorem isColourPreservingAut_iff_cayleyStepFun {S : Set G}
    (φ : addCayley S ≃g addCayley S) :
    IsColourPreservingAut S φ ↔
      ∀ g : G, ∀ s ∈ S, cayleyStepFun φ g s = s ∨ cayleyStepFun φ g s = -s := by
  rw [isColourPreservingAut_iff]
  refine forall_congr' fun g ↦ forall_congr' fun s ↦ imp_congr_right fun _ ↦ ?_
  rw [cayleyStepFun_def, sub_eq_add_neg, neg_add_eq_iff_eq_add, neg_add_eq_iff_eq_add]

/-- Every weak chromatic isomorphism satisfies
`cayleyStepFun φ h s = cayleyStepFun φ g s ∨ cayleyStepFun φ h s = -cayleyStepFun φ g s`. -/
theorem IsWeakChromaticIso.cayleyStepFun_mem_pm {S₁ : Set G₁} {S₂ : Set G₂}
    {φ : addCayley S₁ ≃g addCayley S₂} (hφ : IsWeakChromaticIso S₁ S₂ φ) :
    ∀ g h : G₁, ∀ s ∈ S₁,
      cayleyStepFun φ h s = cayleyStepFun φ g s ∨ cayleyStepFun φ h s = -cayleyStepFun φ g s := by
  rcases isWeakChromaticIso_iff.mp hφ with ⟨π, hπ⟩
  intro g h s hs
  have hstep : ∀ x : G₁,
      cayleyStepFun φ x s = (π ⟨s, hs⟩).1 ∨ cayleyStepFun φ x s = -(π ⟨s, hs⟩).1 := by
    intro x
    rcases hπ x ⟨s, hs⟩ with hx | hx
    · exact Or.inl (by rw [cayleyStepFun_def, hx, neg_add_cancel_left])
    · exact Or.inr (by rw [cayleyStepFun_def, hx, sub_eq_add_neg, neg_add_cancel_left])
  rcases hstep g with hg | hg <;> rcases hstep h with hh | hh
  · exact Or.inl (hh.trans hg.symm)
  · exact Or.inr (by rw [hh, hg])
  · exact Or.inr (by rw [hh, hg, neg_neg])
  · exact Or.inl (hh.trans hg.symm)

/-- Every chromatic isomorphism satisfies
`cayleyStepFun φ h s = cayleyStepFun φ g s ∨ cayleyStepFun φ h s = -cayleyStepFun φ g s`. -/
theorem IsChromaticIso.cayleyStepFun_mem_pm {S₁ : Set G₁} {S₂ : Set G₂}
    {φ : addCayley S₁ ≃g addCayley S₂} (hφ : IsChromaticIso S₁ S₂ φ) :
    ∀ g h : G₁, ∀ s ∈ S₁,
      cayleyStepFun φ h s = cayleyStepFun φ g s ∨ cayleyStepFun φ h s = -cayleyStepFun φ g s :=
  hφ.isWeakChromaticIso.cayleyStepFun_mem_pm

/-- Under symmetric generating sets matching identity membership ($0 \in S_1 \iff 0 \in S_2$),
$\varphi$ is a weak chromatic isomorphism if and only if
`cayleyStepFun φ h s ∈ {± cayleyStepFun φ g s}` for all $g, h \in G_1$ and $s \in S_1$. -/
theorem isWeakChromaticIso_iff_cayleyStepFun {S₁ : Set G₁} {S₂ : Set G₂}
    (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂) (h0 : (0 : G₁) ∈ S₁ ↔ (0 : G₂) ∈ S₂)
    (φ : addCayley S₁ ≃g addCayley S₂) :
    IsWeakChromaticIso S₁ S₂ φ ↔
      ∀ g h : G₁, ∀ s ∈ S₁,
        cayleyStepFun φ h s = cayleyStepFun φ g s ∨ cayleyStepFun φ h s = -cayleyStepFun φ g s := by
  refine ⟨IsWeakChromaticIso.cayleyStepFun_mem_pm, fun hpm ↦ ?_⟩
  refine isWeakChromaticIso_iff.mpr ⟨cayleyStepEquiv hS₁ hS₂ h0 φ 0, fun g s ↦ ?_⟩
  rcases hpm 0 g s.1 s.2 with h1 | h1
  · left
    rw [coe_cayleyStepEquiv, ← h1, add_cayleyStepFun]
  · right
    rw [coe_cayleyStepEquiv, sub_eq_add_neg, ← h1, add_cayleyStepFun]

/-- Under symmetric generating sets matching identity membership ($0 \in S_1 \iff 0 \in S_2$),
$\varphi$ is a chromatic isomorphism if and only if
`cayleyStepFun φ h s ∈ {± cayleyStepFun φ g s}` for all $g, h \in G_1$, $s \in S_1$ and every
element $s \in S_1$ with `2 • s = 0` satisfies `2 • cayleyStepFun φ 0 s = 0`. -/
theorem isChromaticIso_iff_cayleyStepFun {S₁ : Set G₁} {S₂ : Set G₂}
    (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂) (h0 : (0 : G₁) ∈ S₁ ↔ (0 : G₂) ∈ S₂)
    (φ : addCayley S₁ ≃g addCayley S₂) :
    IsChromaticIso S₁ S₂ φ ↔
      (∀ g h : G₁, ∀ s ∈ S₁,
        cayleyStepFun φ h s = cayleyStepFun φ g s ∨
          cayleyStepFun φ h s = -cayleyStepFun φ g s) ∧
      ∀ s ∈ S₁, 2 • s = 0 → 2 • cayleyStepFun φ 0 s = 0 := by
  constructor
  · intro hφ
    refine ⟨hφ.cayleyStepFun_mem_pm, fun s hs hs2 ↦ ?_⟩
    rcases isChromaticIso_iff.mp hφ with ⟨π, hπ_neg, hπ⟩
    have hns : -s ∈ S₁ := (neg_eq_self_iff_forall_neg_mem.mp hS₁) s hs
    have hneg_eq : -s = s := neg_eq_iff_add_eq_zero.mpr (by simpa [two_nsmul] using hs2)
    have hsub : (⟨-s, hns⟩ : S₁) = ⟨s, hs⟩ := Subtype.ext hneg_eq
    have hpi_neg : -(π ⟨s, hs⟩).1 = (π ⟨s, hs⟩).1 := by
      have h := hπ_neg ⟨s, hs⟩ hns
      rw [hsub] at h
      exact h.symm
    have hstep : cayleyStepFun φ 0 s = (π ⟨s, hs⟩).1 := by
      rcases hπ 0 ⟨s, hs⟩ with h1 | h1
      · rw [cayleyStepFun_def, h1, neg_add_cancel_left]
      · rw [cayleyStepFun_def, h1, sub_eq_add_neg, hpi_neg, neg_add_cancel_left]
    rw [hstep, two_nsmul]
    nth_rw 1 [← hpi_neg]
    exact neg_add_cancel _
  · rintro ⟨hpm, hord2⟩
    let π : S₁ ≃ S₂ := cayleyStepEquiv hS₁ hS₂ h0 φ 0
    refine isChromaticIso_iff.mpr ⟨π, ?_, fun g s ↦ ?_⟩
    · intro s hs_neg
      by_cases hs2 : 2 • s.1 = 0
      · have hneg_eq : -s.1 = s.1 :=
          neg_eq_iff_add_eq_zero.mpr (by simpa [two_nsmul] using hs2)
        have hsub : (⟨-s.1, hs_neg⟩ : S₁) = s := Subtype.ext hneg_eq
        have h2pi : 2 • (π s).1 = 0 := by
          simpa [π, coe_cayleyStepEquiv] using hord2 s.1 s.2 hs2
        have hpi_neg : -(π s).1 = (π s).1 :=
          neg_eq_iff_add_eq_zero.mpr (by simpa [two_nsmul] using h2pi)
        rw [hsub, hpi_neg]
      · have hne_sub : (⟨-s.1, hs_neg⟩ : S₁) ≠ s := fun heq ↦ hs2 <| by
          have hval : -s.1 = s.1 := congrArg Subtype.val heq
          rw [two_nsmul]
          nth_rw 1 [← hval]
          exact neg_add_cancel s.1
        have hpi_ne : (π ⟨-s.1, hs_neg⟩).1 ≠ (π s).1 := fun heq ↦
          hne_sub (π.injective (Subtype.ext heq))
        have hsum0 : (π ⟨-s.1, hs_neg⟩).1 + cayleyStepFun φ (-s.1) s.1 = 0 := by
          have h0_eq : φ 0 = φ 0 + ((π ⟨-s.1, hs_neg⟩).1 + cayleyStepFun φ (-s.1) s.1) := by
            calc
              φ 0 = φ (-s.1 + s.1) := by rw [neg_add_cancel]
              _ = φ (-s.1) + cayleyStepFun φ (-s.1) s.1 := (add_cayleyStepFun φ (-s.1) s.1).symm
              _ = (φ 0 + (π ⟨-s.1, hs_neg⟩).1) + cayleyStepFun φ (-s.1) s.1 := by
                have h0s : φ (0 + -s.1) = φ 0 + (π ⟨-s.1, hs_neg⟩).1 := by
                  rw [coe_cayleyStepEquiv, add_cayleyStepFun]
                rw [zero_add] at h0s
                rw [h0s]
              _ = φ 0 + ((π ⟨-s.1, hs_neg⟩).1 + cayleyStepFun φ (-s.1) s.1) := add_assoc _ _ _
          exact add_left_cancel (a := φ 0) (by simpa using h0_eq.symm)
        have hpi_opp : (π ⟨-s.1, hs_neg⟩).1 = -cayleyStepFun φ (-s.1) s.1 :=
          eq_neg_of_add_eq_zero_left hsum0
        rcases hpm 0 (-s.1) s.1 s.2 with h1 | h1
        · rw [hpi_opp, h1, coe_cayleyStepEquiv]
        · exact absurd (by simpa [π, coe_cayleyStepEquiv, h1] using hpi_opp) hpi_ne
    · rcases hpm 0 g s.1 s.2 with h1 | h1
      · left
        rw [coe_cayleyStepEquiv, ← h1, add_cayleyStepFun]
      · right
        rw [coe_cayleyStepEquiv, sub_eq_add_neg, ← h1, add_cayleyStepFun]

/-- For a finite symmetric generating set $S$ in an abelian group, an automorphism $\varphi$ of
$\mathrm{Cay}(G; S)$ is chromatic if and only if
`cayleyStepFun φ h s ∈ {± cayleyStepFun φ g s}` for all $g, h \in G$ and $s \in S$. -/
theorem isChromaticIso_self_iff_cayleyStepFun_of_finite {A : Type*} [AddCommGroup A]
    {S : Set A} (hfin : S.Finite) (hS : -S = S) (φ : addCayley S ≃g addCayley S) :
    IsChromaticIso S S φ ↔
      ∀ g h : A, ∀ s ∈ S,
        cayleyStepFun φ h s = cayleyStepFun φ g s ∨ cayleyStepFun φ h s = -cayleyStepFun φ g s := by
  rw [isChromaticIso_self_iff_isWeakChromaticIso_of_finite hfin φ,
    isWeakChromaticIso_iff_cayleyStepFun hS hS Iff.rfl]

private lemma reachable_addCayley_pm_iff_mem_zmultiples {A : Type*} [AddGroup A]
    (a u v : A) :
    (addCayley ({a, -a} : Set A)).Reachable u v ↔ -u + v ∈ AddSubgroup.zmultiples a := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => simp
    | @cons x z c hadj _ ih =>
      have hxz : -x + z ∈ AddSubgroup.zmultiples a := by
        rcases ((addCayley_adj _ x z).mp hadj).2 with (h | h) | (h | h)
        · exact h ▸ AddSubgroup.mem_zmultiples a
        · exact h ▸ (AddSubgroup.zmultiples a).neg_mem (AddSubgroup.mem_zmultiples a)
        · have hneg : -(-z + x) = -x + z := by simp [neg_add_rev]
          rw [← hneg, h]
          exact (AddSubgroup.zmultiples a).neg_mem (AddSubgroup.mem_zmultiples a)
        · have hneg : -(-z + x) = -x + z := by simp [neg_add_rev]
          rw [← hneg, h, neg_neg]
          exact AddSubgroup.mem_zmultiples a
      have hsum : (-x + z) + (-z + c) = -x + c := by simp [add_assoc]
      rw [← hsum]
      exact (AddSubgroup.zmultiples a).add_mem hxz ih
  · rintro ⟨k, hk⟩
    change k • a = -u + v at hk
    have hv : v = u + k • a := by
      rw [hk]
      simp [add_neg_cancel_left]
    rw [hv]
    have hnat : ∀ (x : A) (n : ℕ), (addCayley ({a, -a} : Set A)).Reachable x (x + n • a) := by
      intro x n
      induction n with
      | zero => simp
      | succ n ih =>
        by_cases ha0 : a = 0
        · simp [ha0]
        · have hadj : (addCayley ({a, -a} : Set A)).Adj (x + n • a) ((x + n • a) + a) := by
            rw [addCayley_adj]
            refine ⟨fun heq ↦ ha0 (by simpa using heq.symm), Or.inl ?_⟩
            rw [neg_add_cancel_left]
            exact Set.mem_insert _ _
          have hstep : (addCayley ({a, -a} : Set A)).Reachable (x + n • a) ((x + n • a) + a) :=
            hadj.reachable
          simpa [succ_nsmul, add_assoc] using ih.trans hstep
    have hnat_neg : ∀ (x : A) (n : ℕ),
        (addCayley ({a, -a} : Set A)).Reachable x (x + n • (-a)) := by
      intro x n
      induction n with
      | zero => simp
      | succ n ih =>
        by_cases ha0 : a = 0
        · simp [ha0]
        · have hadj : (addCayley ({a, -a} : Set A)).Adj (x + n • (-a)) ((x + n • (-a)) + (-a)) := by
            rw [addCayley_adj]
            refine ⟨fun heq ↦ ha0 (by simpa using heq.symm), Or.inl ?_⟩
            rw [neg_add_cancel_left]
            exact Set.mem_insert_of_mem _ rfl
          have hstep : (addCayley ({a, -a} : Set A)).Reachable
              (x + n • (-a)) ((x + n • (-a)) + (-a)) := hadj.reachable
          simpa [succ_nsmul, add_assoc] using ih.trans hstep
    cases k with
    | ofNat n => simpa using hnat u n
    | negSucc n =>
      simpa [negSucc_zsmul, smul_neg] using hnat_neg u (n + 1)

private def addCayleyPmIsoOfIsChromaticIso {S₁ : Set G₁} {S₂ : Set G₂}
    (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂) {φ : addCayley S₁ ≃g addCayley S₂}
    (π : S₁ ≃ S₂)
    (hπ_neg : ∀ a : S₁, ∀ ha : -a.1 ∈ S₁, (π ⟨-a.1, ha⟩).1 = -(π a).1)
    (hπ : ∀ u : G₁, ∀ a : S₁, φ (u + a.1) = φ u + (π a).1 ∨ φ (u + a.1) = φ u - (π a).1)
    {s : G₁} (hs : s ∈ S₁) :
    addCayley ({s, -s} : Set G₁) ≃g addCayley ({(π ⟨s, hs⟩).1, -(π ⟨s, hs⟩).1} : Set G₂) where
  toEquiv := φ.toEquiv
  map_rel_iff' {u v} := by
    let y : G₂ := (π ⟨s, hs⟩).1
    have hS₁pm : -({s, -s} : Set G₁) = {s, -s} := by
      ext x
      simp only [Set.mem_neg, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (h | h)
        · exact Or.inr (neg_eq_iff_eq_neg.mp h)
        · exact Or.inl (by rw [← neg_neg x, h, neg_neg])
      · rintro (rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl (neg_neg s)
    have hS₂pm : -({y, -y} : Set G₂) = {y, -y} := by
      ext x
      simp only [Set.mem_neg, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (h | h)
        · exact Or.inr (neg_eq_iff_eq_neg.mp h)
        · exact Or.inl (by rw [← neg_neg x, h, neg_neg])
      · rintro (rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl (neg_neg y)
    change (addCayley {y, -y}).Adj (φ u) (φ v) ↔ (addCayley {s, -s}).Adj u v
    rw [addCayley_adj_of_neg_eq hS₁pm, addCayley_adj_of_neg_eq hS₂pm]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    have hs' : -s ∈ S₁ := (neg_eq_self_iff_forall_neg_mem.mp hS₁) s hs
    have hpi_neg_s : (π ⟨-s, hs'⟩).1 = -y := hπ_neg ⟨s, hs⟩ hs'
    constructor
    · rintro ⟨huv, hstep⟩
      refine ⟨huv, ?_⟩
      have hadj₂ : (addCayley S₂).Adj (φ u) (φ v) := by
        rw [addCayley_adj_of_neg_eq hS₂]
        refine ⟨fun heq ↦ huv (φ.injective heq), ?_⟩
        rcases hstep with h1 | h1
        · exact h1 ▸ (π ⟨s, hs⟩).2
        · exact h1 ▸ (neg_eq_self_iff_forall_neg_mem.mp hS₂) y (π ⟨s, hs⟩).2
      have hadj₁ : (addCayley S₁).Adj u v := φ.map_rel_iff.mp hadj₂
      have ht : -u + v ∈ S₁ := ((addCayley_adj_of_neg_eq hS₁).mp hadj₁).2
      let t : S₁ := ⟨-u + v, ht⟩
      have hv : v = u + t.1 := (add_neg_cancel_left u v).symm
      have hpm_t : -(φ u) + φ v = (π t).1 ∨ -(φ u) + φ v = -(π t).1 := by
        rcases hπ u t with h2 | h2
        · exact Or.inl (by rw [hv, h2, neg_add_cancel_left])
        · exact Or.inr (by rw [hv, h2, sub_eq_add_neg, neg_add_cancel_left])
      rcases hstep with h1 | h1 <;> rcases hpm_t with h2 | h2
      · left
        have heq : (π t).1 = (π ⟨s, hs⟩).1 := h2.symm.trans h1
        exact congrArg Subtype.val (π.injective (Subtype.ext heq))
      · right
        have heq : (π t).1 = (π ⟨-s, hs'⟩).1 := by
          rw [hpi_neg_s]
          exact neg_injective (by rw [neg_neg, ← h2, h1])
        exact congrArg Subtype.val (π.injective (Subtype.ext heq))
      · right
        have heq : (π t).1 = (π ⟨-s, hs'⟩).1 := h2.symm.trans (h1.trans hpi_neg_s.symm)
        exact congrArg Subtype.val (π.injective (Subtype.ext heq))
      · left
        have heq : (π t).1 = (π ⟨s, hs⟩).1 := neg_injective (h2.symm.trans h1)
        exact congrArg Subtype.val (π.injective (Subtype.ext heq))
    · rintro ⟨huv, hstep⟩
      refine ⟨huv, ?_⟩
      rcases hstep with h1 | h1
      · have hv : v = u + s := eq_add_of_neg_add_eq h1
        rcases hπ u ⟨s, hs⟩ with h2 | h2
        · left
          change φ (u + s) = φ u + y at h2
          rw [hv, h2, neg_add_cancel_left]
        · right
          change φ (u + s) = φ u - y at h2
          rw [hv, h2, sub_eq_add_neg, neg_add_cancel_left]
      · have hv : v = u + -s := eq_add_of_neg_add_eq h1
        rcases hπ u ⟨-s, hs'⟩ with h2 | h2
        · right
          change φ (u + -s) = φ u + (π ⟨-s, hs'⟩).1 at h2
          rw [hv, h2, hpi_neg_s, neg_add_cancel_left]
        · left
          change φ (u + -s) = φ u - (π ⟨-s, hs'⟩).1 at h2
          rw [hv, h2, hpi_neg_s, sub_neg_eq_add, neg_add_cancel_left]

/-- For a chromatic isomorphism $\varphi$ between symmetric Cayley graphs, `cayleyStepFun φ g s`
has the same additive order as $s$. -/
theorem IsChromaticIso.addOrderOf_cayleyStepFun {S₁ : Set G₁} {S₂ : Set G₂}
    (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    {φ : addCayley S₁ ≃g addCayley S₂} (hφ : IsChromaticIso S₁ S₂ φ)
    (g : G₁) {s : G₁} (hs : s ∈ S₁) :
    addOrderOf (cayleyStepFun φ g s) = addOrderOf s := by
  rcases isChromaticIso_iff.mp hφ with ⟨π, hπ_neg, hπ⟩
  let y : G₂ := (π ⟨s, hs⟩).1
  let ψ := addCayleyPmIsoOfIsChromaticIso hS₁ hS₂ π hπ_neg hπ hs
  let R₁ := {v : G₁ // (addCayley ({s, -s} : Set G₁)).Reachable g v}
  let R₂ := {w : G₂ // (addCayley ({y, -y} : Set G₂)).Reachable (φ g) w}
  let e₁ : R₁ ≃ AddSubgroup.zmultiples s :=
    { toFun := fun v ↦ ⟨-g + v.1, (reachable_addCayley_pm_iff_mem_zmultiples s g v.1).mp v.2⟩
      invFun := fun z ↦
        ⟨g + z.1, (reachable_addCayley_pm_iff_mem_zmultiples s g (g + z.1)).mpr (by simp [z.2])⟩
      left_inv := fun v ↦ Subtype.ext (by simp)
      right_inv := fun z ↦ Subtype.ext (by simp) }
  let e₂ : R₂ ≃ AddSubgroup.zmultiples y :=
    { toFun := fun w ↦
        ⟨-(φ g) + w.1, (reachable_addCayley_pm_iff_mem_zmultiples y (φ g) w.1).mp w.2⟩
      invFun := fun z ↦
        ⟨φ g + z.1,
          (reachable_addCayley_pm_iff_mem_zmultiples y (φ g) (φ g + z.1)).mpr (by simp [z.2])⟩
      left_inv := fun w ↦ Subtype.ext (by simp)
      right_inv := fun z ↦ Subtype.ext (by simp) }
  let eIso : R₁ ≃ R₂ :=
    { toFun := fun v ↦ ⟨φ v.1, v.2.map ψ.toHom⟩
      invFun := fun w ↦ ⟨φ.symm w.1, by
        have hw := w.2.map ψ.symm.toHom
        change (addCayley {s, -s}).Reachable (φ.symm (φ g)) (φ.symm w.1) at hw
        rwa [φ.symm_apply_apply g] at hw⟩
      left_inv := fun v ↦ Subtype.ext (φ.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (φ.apply_symm_apply w.1) }
  have hord_y : addOrderOf y = addOrderOf s := by
    rw [← Nat.card_zmultiples y, ← Nat.card_zmultiples s]
    exact Nat.card_congr (e₂.symm.trans (eIso.symm.trans e₁))
  rcases hπ g ⟨s, hs⟩ with hstep | hstep
  · have hstep' : cayleyStepFun φ g s = y := by
      rw [cayleyStepFun_def, hstep, neg_add_cancel_left]
    rw [hstep', hord_y]
  · have hstep' : cayleyStepFun φ g s = -y := by
      rw [cayleyStepFun_def, hstep, sub_eq_add_neg, neg_add_cancel_left]
    rw [hstep', addOrderOf_neg, hord_y]

/-- Equivalence version of `IsChromaticIso.addOrderOf_cayleyStepFun` for `stepEquiv`. -/
theorem IsChromaticIso.addOrderOf_stepEquiv {S₁ : Set G₁} {S₂ : Set G₂}
    (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    {φ : addCayley S₁ ≃g addCayley S₂} (hφ : IsChromaticIso S₁ S₂ φ)
    (g : G₁) (s : S₁) :
    addOrderOf (hφ.stepEquiv hS₁ hS₂ g s : G₂) = addOrderOf s.1 := by
  rw [IsChromaticIso.coe_stepEquiv]
  exact hφ.addOrderOf_cayleyStepFun hS₁ hS₂ g s.2

/-- For a chromatic isomorphism $\varphi$ between symmetric Cayley graphs,
`cayleyStepFun φ (g + k • s) s = cayleyStepFun φ g s` for all $k \in \mathbb{Z}$. -/
theorem IsChromaticIso.cayleyStepFun_add_zsmul {S₁ : Set G₁} {S₂ : Set G₂}
    (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    {φ : addCayley S₁ ≃g addCayley S₂} (hφ : IsChromaticIso S₁ S₂ φ)
    (g : G₁) {s : G₁} (hs : s ∈ S₁) (k : ℤ) :
    cayleyStepFun φ (g + k • s) s = cayleyStepFun φ g s := by
  have hstep1 : ∀ x : G₁, cayleyStepFun φ (x + s) s = cayleyStepFun φ x s := by
    intro x
    by_contra hne
    have hneg : cayleyStepFun φ (x + s) s = -cayleyStepFun φ x s :=
      (hφ.cayleyStepFun_mem_pm x (x + s) s hs).resolve_left hne
    have h2s_eq : φ (x + (s + s)) = φ x := by
      calc
        φ (x + (s + s)) = φ ((x + s) + s) := by rw [add_assoc]
        _ = φ (x + s) + cayleyStepFun φ (x + s) s := (add_cayleyStepFun φ (x + s) s).symm
        _ = (φ x + cayleyStepFun φ x s) + -cayleyStepFun φ x s := by
          rw [← add_cayleyStepFun φ x s, hneg]
        _ = φ x := by rw [add_assoc, add_neg_cancel, add_zero]
    have hs2 : 2 • s = 0 := by
      rw [two_nsmul]
      exact add_left_cancel (a := x) (by simpa using φ.injective h2s_eq)
    have hord_dvd : addOrderOf (cayleyStepFun φ x s) ∣ 2 := by
      rw [hφ.addOrderOf_cayleyStepFun hS₁ hS₂ x hs, addOrderOf_dvd_iff_nsmul_eq_zero]
      exact hs2
    have h2step : 2 • cayleyStepFun φ x s = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp hord_dvd
    have hself : -cayleyStepFun φ x s = cayleyStepFun φ x s :=
      neg_eq_iff_add_eq_zero.mpr (by simpa [two_nsmul] using h2step)
    exact hne (hneg.trans hself)
  have hnat : ∀ (x : G₁) (n : ℕ), cayleyStepFun φ (x + (n : ℤ) • s) s = cayleyStepFun φ x s := by
    intro x n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsucc : x + ((n + 1 : ℕ) : ℤ) • s = (x + (n : ℤ) • s) + s := by
        rw [Nat.cast_succ, add_zsmul, one_zsmul, add_assoc]
      rw [hsucc, hstep1, ih]
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    exact hnat g k
  · have hnk : 0 ≤ -k := by omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hnk
    have hback : (g + k • s) + (n : ℤ) • s = g := by
      rw [add_assoc, ← add_zsmul, ← hn, add_neg_cancel, zero_zsmul, add_zero]
    have hstep := hnat (g + k • s) n
    rw [hback] at hstep
    exact hstep.symm

/-- Equivalence version of `IsChromaticIso.cayleyStepFun_add_zsmul` for `stepEquiv`. -/
theorem IsChromaticIso.stepEquiv_add_zsmul {S₁ : Set G₁} {S₂ : Set G₂}
    (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    {φ : addCayley S₁ ≃g addCayley S₂} (hφ : IsChromaticIso S₁ S₂ φ)
    (g : G₁) (s : S₁) (k : ℤ) :
    hφ.stepEquiv hS₁ hS₂ (g + k • s.1) s = hφ.stepEquiv hS₁ hS₂ g s := by
  apply Subtype.ext
  rw [IsChromaticIso.coe_stepEquiv, IsChromaticIso.coe_stepEquiv]
  exact hφ.cayleyStepFun_add_zsmul hS₁ hS₂ g s.2 k

/-- For a chromatic isomorphism $\varphi$ between symmetric Cayley graphs,
$\varphi(g + k s) = \varphi(g) + k \pi^\varphi_g(s)$ for all $k \in \mathbb{Z}$. -/
theorem IsChromaticIso.apply_add_zsmul {S₁ : Set G₁} {S₂ : Set G₂}
    (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    {φ : addCayley S₁ ≃g addCayley S₂} (hφ : IsChromaticIso S₁ S₂ φ)
    (g : G₁) {s : G₁} (hs : s ∈ S₁) (k : ℤ) :
    φ (g + k • s) = φ g + k • cayleyStepFun φ g s := by
  have hnat : ∀ (x : G₁) (n : ℕ),
      φ (x + (n : ℤ) • s) = φ x + (n : ℤ) • cayleyStepFun φ x s := by
    intro x n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsucc : x + ((n + 1 : ℕ) : ℤ) • s = (x + (n : ℤ) • s) + s := by
        rw [Nat.cast_succ, add_zsmul, one_zsmul, add_assoc]
      rw [hsucc, ← add_cayleyStepFun φ (x + (n : ℤ) • s) s, ih,
        hφ.cayleyStepFun_add_zsmul hS₁ hS₂ x hs n, Nat.cast_succ, add_zsmul, one_zsmul, add_assoc]
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    exact hnat g k
  · have hnk : 0 ≤ -k := by omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hnk
    have hback : (g + k • s) + (n : ℤ) • s = g := by
      rw [add_assoc, ← add_zsmul, ← hn, add_neg_cancel, zero_zsmul, add_zero]
    have hfg := hnat (g + k • s) n
    rw [hback, hφ.cayleyStepFun_add_zsmul hS₁ hS₂ g hs k, ← hn] at hfg
    calc
      φ (g + k • s) =
          (φ (g + k • s) + (-k) • cayleyStepFun φ g s) + k • cayleyStepFun φ g s := by
        rw [add_assoc, ← add_zsmul, neg_add_cancel, zero_zsmul, add_zero]
      _ = φ g + k • cayleyStepFun φ g s := by rw [← hfg]

end StepLemma

section OrderFour

private lemma addOrderOf_eq_four_of_nsmul {A : Type*} [AddGroup A] {x : A}
    (h4 : 4 • x = 0) (h2 : 2 • x ≠ 0) : addOrderOf x = 4 := by
  have hdvd4 : addOrderOf x ∣ 4 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h4
  have hndvd2 : ¬ addOrderOf x ∣ 2 := fun h ↦ h2 (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  have hpos : 0 < addOrderOf x := Nat.pos_of_dvd_of_pos hdvd4 (by decide)
  have hle : addOrderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
  have hcases : addOrderOf x = 1 ∨ addOrderOf x = 2 ∨ addOrderOf x = 3 ∨ addOrderOf x = 4 := by
    omega
  rcases hcases with h | h | h | h
  · rw [h] at hndvd2; exact absurd (one_dvd 2) hndvd2
  · rw [h] at hndvd2; exact absurd dvd_rfl hndvd2
  · exfalso; rw [h] at hdvd4; revert hdvd4; decide
  · exact h

private lemma zmultiples_inf_eq_zmultiples_two_nsmul {A : Type*} [AddCommGroup A] {s t : A}
    (hs4 : addOrderOf s = 4) (ht4 : addOrderOf t = 4) (h2 : 2 • s = 2 • t)
    (ht_not_mem : t ∉ AddSubgroup.zmultiples s) :
    AddSubgroup.zmultiples s ⊓ AddSubgroup.zmultiples t = AddSubgroup.zmultiples (2 • s) := by
  have h4t : 4 • t = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [ht4])
  have h2s_ne : 2 • s ≠ 0 := by
    intro h
    have hdvd : addOrderOf s ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
    rw [hs4] at hdvd
    revert hdvd
    decide
  have h2s_z : (2 : ℤ) • s = 2 • s := by rw [two_zsmul, two_nsmul]
  have h2t_z : (2 : ℤ) • t = 2 • t := by rw [two_zsmul, two_nsmul]
  apply le_antisymm
  · intro x ⟨hxs, hxt⟩
    rcases AddSubgroup.mem_zmultiples_iff.mp hxs with ⟨k, rfl⟩
    rcases Int.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
    · refine ⟨q, ?_⟩
      change q • (2 • s) = k • s
      rw [← h2s_z, ← mul_zsmul, mul_comm q 2, two_mul, ← hq]
    · exfalso
      have hkq : k • s = q • (2 • s) + s := by
        rw [hq, add_zsmul, one_zsmul, ← h2s_z, ← mul_zsmul, mul_comm q 2]
      have hs_in_t : s ∈ AddSubgroup.zmultiples t := by
        have hq2t : q • (2 • s) ∈ AddSubgroup.zmultiples t := by
          rw [h2]
          refine ⟨2 * q, ?_⟩
          change (2 * q) • t = q • (2 • t)
          rw [← h2t_z, ← mul_zsmul, mul_comm q 2]
        have hsub : k • s - q • (2 • s) ∈ AddSubgroup.zmultiples t :=
          (AddSubgroup.zmultiples t).sub_mem hxt hq2t
        rwa [hkq, add_sub_cancel_left] at hsub
      rcases AddSubgroup.mem_zmultiples_iff.mp hs_in_t with ⟨j, hj⟩
      change j • t = s at hj
      rcases Int.even_or_odd j with ⟨r, hjr⟩ | ⟨r, hjr⟩
      · apply h2s_ne
        have h4t_z : (4 : ℤ) • t = 0 := by
          change ((4 : ℕ) : ℤ) • t = 0
          rw [natCast_zsmul, h4t]
        calc
          2 • s = (2 : ℤ) • s := h2s_z.symm
          _ = (2 : ℤ) • (j • t) := by rw [← hj]
          _ = (2 * (r + r) : ℤ) • t := by rw [hjr, ← mul_zsmul]
          _ = r • ((4 : ℤ) • t) := by
            have h22 : (2 * 2 : ℤ) = 4 := rfl
            rw [← two_mul r, ← mul_assoc, h22, mul_comm 4 r, mul_zsmul]
          _ = 0 := by rw [h4t_z, smul_zero]
      · have hs_eq : s = r • (2 • s) + t := by
          nth_rw 1 [← hj]
          rw [hjr, add_zsmul, one_zsmul, h2, ← h2t_z, ← mul_zsmul, mul_comm r 2]
        have ht_eq : (1 - 2 * r) • s = t := by
          rw [sub_zsmul, one_zsmul, mul_comm (2 : ℤ) r, mul_zsmul, h2s_z, ← sub_eq_add_neg]
          exact (eq_sub_of_add_eq' hs_eq.symm).symm
        exact ht_not_mem ⟨1 - 2 * r, ht_eq⟩
  · refine le_inf ?_ ?_
    · rw [AddSubgroup.zmultiples_le]
      exact ⟨(2 : ℤ), h2s_z⟩
    · rw [AddSubgroup.zmultiples_le, h2]
      exact ⟨(2 : ℤ), h2t_z⟩

/-- If a chromatic isomorphism between symmetric abelian Cayley graphs has
`cayleyStepFun φ (g + t) s ≠ cayleyStepFun φ g s` for $s, t \in S_1$, then $s$ and $t$ both
have order $4$ with $2s = 2t$, $\langle s \rangle \cap \langle t \rangle = \langle 2s \rangle$,
and the step vectors flip sign upon translating by the other generator. -/
theorem IsChromaticIso.order_four_of_cayleyStepFun_add_ne
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    {S₁ : Set A₁} {S₂ : Set A₂} (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    {φ : addCayley S₁ ≃g addCayley S₂} (hφ : IsChromaticIso S₁ S₂ φ)
    {g s t : A₁} (hs : s ∈ S₁) (ht : t ∈ S₁)
    (hneq : cayleyStepFun φ (g + t) s ≠ cayleyStepFun φ g s) :
    addOrderOf s = 4 ∧ addOrderOf t = 4 ∧ 2 • s = 2 • t ∧
      AddSubgroup.zmultiples s ⊓ AddSubgroup.zmultiples t = AddSubgroup.zmultiples (2 • s) ∧
      cayleyStepFun φ (g + t) s = -cayleyStepFun φ g s ∧
      cayleyStepFun φ (g + s) t = -cayleyStepFun φ g t ∧
      cayleyStepFun φ (g + s) t ≠ cayleyStepFun φ g t := by
  have hs_gt : cayleyStepFun φ (g + t) s = -cayleyStepFun φ g s :=
    (hφ.cayleyStepFun_mem_pm g (g + t) s hs).resolve_left hneq
  have h2s'_ne : 2 • cayleyStepFun φ g s ≠ 0 := by
    intro h
    apply hneq
    rw [hs_gt]
    exact neg_eq_iff_add_eq_zero.mpr (by simpa [two_nsmul] using h)
  have hsum_eq : φ (g + s + t) = φ (g + t + s) := by rw [add_right_comm]
  have hcomm_step :
      φ g + cayleyStepFun φ g s + cayleyStepFun φ (g + s) t =
        φ g + cayleyStepFun φ g t + -cayleyStepFun φ g s := by
    calc
      φ g + cayleyStepFun φ g s + cayleyStepFun φ (g + s) t
          = φ (g + s) + cayleyStepFun φ (g + s) t := by rw [add_cayleyStepFun φ g s]
      _ = φ (g + s + t) := add_cayleyStepFun φ (g + s) t
      _ = φ (g + t + s) := hsum_eq
      _ = φ (g + t) + cayleyStepFun φ (g + t) s := (add_cayleyStepFun φ (g + t) s).symm
      _ = φ g + cayleyStepFun φ g t + -cayleyStepFun φ g s := by
        rw [← add_cayleyStepFun φ g t, hs_gt]
  have hstep_t_eq :
      cayleyStepFun φ (g + s) t = cayleyStepFun φ g t - 2 • cayleyStepFun φ g s := by
    have h1 : cayleyStepFun φ g s + cayleyStepFun φ (g + s) t =
        cayleyStepFun φ g t + -cayleyStepFun φ g s := by
      apply add_left_cancel (a := φ g)
      rw [add_assoc, add_assoc] at hcomm_step
      exact hcomm_step
    rw [two_nsmul, eq_sub_iff_add_eq, ← add_assoc, add_comm (cayleyStepFun φ (g + s) t), h1,
      add_assoc, neg_add_cancel, add_zero]
  have hneq_t : cayleyStepFun φ (g + s) t ≠ cayleyStepFun φ g t := by
    intro h
    rw [h] at hstep_t_eq
    apply h2s'_ne
    exact sub_eq_zero.mp (by simpa using hstep_t_eq.symm)
  have ht_gs : cayleyStepFun φ (g + s) t = -cayleyStepFun φ g t :=
    (hφ.cayleyStepFun_mem_pm g (g + s) t ht).resolve_left hneq_t
  have h2_step : 2 • cayleyStepFun φ g s = 2 • cayleyStepFun φ g t := by
    have h := ht_gs.symm.trans hstep_t_eq
    rw [two_nsmul] at h
    have h' : cayleyStepFun φ g t =
        -cayleyStepFun φ g t + (cayleyStepFun φ g s + cayleyStepFun φ g s) :=
      eq_add_of_sub_eq h.symm
    have h'' : cayleyStepFun φ g t + cayleyStepFun φ g t =
        cayleyStepFun φ g t + (-cayleyStepFun φ g t +
          (cayleyStepFun φ g s + cayleyStepFun φ g s)) := congrArg (cayleyStepFun φ g t + ·) h'
    rw [add_neg_cancel_left] at h''
    rw [two_nsmul, two_nsmul]
    exact h''.symm
  have h2_eq : 2 • s = 2 • t := by
    have h2s_φ := hφ.apply_add_zsmul hS₁ hS₂ g hs 2
    have h2t_φ := hφ.apply_add_zsmul hS₁ hS₂ g ht 2
    have h2s_z : (2 : ℤ) • cayleyStepFun φ g s = (2 : ℤ) • cayleyStepFun φ g t := by
      rw [two_zsmul, two_zsmul, ← two_nsmul, ← two_nsmul]
      exact h2_step
    have hφ_eq : φ (g + (2 : ℤ) • s) = φ (g + (2 : ℤ) • t) := by
      rw [h2s_φ, h2t_φ, h2s_z]
    have hg_eq : g + (2 : ℤ) • s = g + (2 : ℤ) • t := φ.injective hφ_eq
    have h2_z : (2 : ℤ) • s = (2 : ℤ) • t := add_left_cancel hg_eq
    have h2s_z' : (2 : ℤ) • s = 2 • s := by rw [two_zsmul, two_nsmul]
    have h2t_z' : (2 : ℤ) • t = 2 • t := by rw [two_zsmul, two_nsmul]
    rwa [h2s_z', h2t_z'] at h2_z
  have h4s'_eq : 4 • cayleyStepFun φ g s = 0 := by
    have h3s_φ := hφ.apply_add_zsmul hS₁ hS₂ g hs 3
    have h2t_φ := hφ.apply_add_zsmul hS₁ hS₂ (g + s) ht 2
    have h3s_eq : g + (3 : ℤ) • s = (g + s) + (2 : ℤ) • t := by
      have h2_z : (2 : ℤ) • s = (2 : ℤ) • t := by
        rw [two_zsmul, two_zsmul, ← two_nsmul, ← two_nsmul]
        exact h2_eq
      rw [← h2_z, add_assoc]
      have h1_z : (1 : ℤ) • s = s := one_zsmul s
      nth_rw 2 [← h1_z]
      rw [← add_zsmul]
      have h12 : (1 + 2 : ℤ) = 3 := rfl
      rw [h12]
    have hlhs : φ (g + (3 : ℤ) • s) = φ g + (3 : ℤ) • cayleyStepFun φ g s := h3s_φ
    have hrhs : φ ((g + s) + (2 : ℤ) • t) = φ g + -cayleyStepFun φ g s := by
      rw [h2t_φ, ← add_cayleyStepFun φ g s, ht_gs]
      have h2_z : (2 : ℤ) • (-cayleyStepFun φ g t) = -((2 : ℤ) • cayleyStepFun φ g s) := by
        rw [smul_neg, neg_inj, two_zsmul, two_zsmul, ← two_nsmul, ← two_nsmul]
        exact h2_step.symm
      rw [h2_z, add_assoc]
      congr 1
      rw [two_zsmul, neg_add, ← add_assoc, add_neg_cancel, zero_add]
    have heq_neg : (3 : ℤ) • cayleyStepFun φ g s = -cayleyStepFun φ g s := by
      apply add_left_cancel (a := φ g)
      rw [← hlhs, ← hrhs, h3s_eq]
    have h4_z : (4 : ℤ) • cayleyStepFun φ g s = 0 := by
      have h31 : (4 : ℤ) • cayleyStepFun φ g s =
          (3 : ℤ) • cayleyStepFun φ g s + cayleyStepFun φ g s := by
        have : (4 : ℤ) = 3 + 1 := rfl
        rw [this, add_zsmul, one_zsmul]
      rw [h31, heq_neg, neg_add_cancel]
    change ((4 : ℕ) : ℤ) • cayleyStepFun φ g s = 0 at h4_z
    rwa [natCast_zsmul] at h4_z
  have h4t'_eq : 4 • cayleyStepFun φ g t = 0 := by
    have h22 : 2 * 2 = 4 := rfl
    rw [← h22, mul_nsmul, ← h2_step, ← mul_nsmul, h22]
    exact h4s'_eq
  have h2t'_ne : 2 • cayleyStepFun φ g t ≠ 0 := by
    rw [← h2_step]; exact h2s'_ne
  have hs'_ord : addOrderOf (cayleyStepFun φ g s) = 4 :=
    addOrderOf_eq_four_of_nsmul h4s'_eq h2s'_ne
  have ht'_ord : addOrderOf (cayleyStepFun φ g t) = 4 :=
    addOrderOf_eq_four_of_nsmul h4t'_eq h2t'_ne
  have hs_ord : addOrderOf s = 4 := (hφ.addOrderOf_cayleyStepFun hS₁ hS₂ g hs).symm.trans hs'_ord
  have ht_ord : addOrderOf t = 4 := (hφ.addOrderOf_cayleyStepFun hS₁ hS₂ g ht).symm.trans ht'_ord
  have ht_not_mem : t ∉ AddSubgroup.zmultiples s := by
    rintro ⟨k, hk⟩
    apply hneq
    rw [← hk]
    exact hφ.cayleyStepFun_add_zsmul hS₁ hS₂ g hs k
  have hinf :
      AddSubgroup.zmultiples s ⊓ AddSubgroup.zmultiples t = AddSubgroup.zmultiples (2 • s) :=
    zmultiples_inf_eq_zmultiples_two_nsmul hs_ord ht_ord h2_eq ht_not_mem
  exact ⟨hs_ord, ht_ord, h2_eq, hinf, hs_gt, ht_gs, hneq_t⟩

/-- For a chromatic isomorphism between symmetric abelian Cayley graphs, `cayleyStepFun φ g s` is
invariant under translating $g$ by any element of
$\langle T(S_1, 2s) \rangle \sqcup \langle s \rangle$. -/
theorem IsChromaticIso.cayleyStepFun_add_of_mem_sup_zmultiples
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    {S₁ : Set A₁} {S₂ : Set A₂} (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    {φ : addCayley S₁ ≃g addCayley S₂} (hφ : IsChromaticIso S₁ S₂ φ)
    (g : A₁) {s : A₁} (hs : s ∈ S₁)
    {h : A₁}
    (hh : h ∈ AddSubgroup.closure (abelianCayleyTSet S₁ (2 • s)) ⊔ AddSubgroup.zmultiples s) :
    cayleyStepFun φ (g + h) s = cayleyStepFun φ g s := by
  let K : AddSubgroup A₁ :=
    { carrier := {x : A₁ | ∀ y : A₁, cayleyStepFun φ (y + x) s = cayleyStepFun φ y s}
      zero_mem' := fun y ↦ by simp
      add_mem' := fun {x₁ x₂} hx₁ hx₂ y ↦ by
        rw [← add_assoc, hx₂ (y + x₁), hx₁ y]
      neg_mem' := fun {x} hx y ↦ by
        have := hx (y + -x)
        simpa [add_assoc] using this.symm }
  have hs_mem : s ∈ K := fun y ↦ by
    simpa using hφ.cayleyStepFun_add_zsmul hS₁ hS₂ y hs 1
  have hz_le : AddSubgroup.zmultiples s ≤ K := AddSubgroup.zmultiples_le.mpr hs_mem
  have hT_le : AddSubgroup.closure (abelianCayleyTSet S₁ (2 • s)) ≤ K := by
    rw [AddSubgroup.closure_le]
    intro t ht y
    rw [mem_abelianCayleyTSet_iff] at ht
    rcases ht with ⟨htS, ht2⟩ | rfl
    · by_contra hne
      have h2eq := (hφ.order_four_of_cayleyStepFun_add_ne hS₁ hS₂ hs htS hne).2.2.1
      exact ht2 h2eq.symm
    · exact (K.nsmul_mem hs_mem 2) y
  have hsup_le :
      AddSubgroup.closure (abelianCayleyTSet S₁ (2 • s)) ⊔ AddSubgroup.zmultiples s ≤ K :=
    sup_le hT_le hz_le
  exact (hsup_le hh) g

/-- For a chromatic isomorphism between symmetric abelian Cayley graphs, `cayleyStepFun φ g s` is
invariant under translating $g$ by any element of $\langle T(S_1, 2s) \rangle$. -/
theorem IsChromaticIso.cayleyStepFun_add_of_mem_closure_abelianCayleyTSet
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    {S₁ : Set A₁} {S₂ : Set A₂} (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    {φ : addCayley S₁ ≃g addCayley S₂} (hφ : IsChromaticIso S₁ S₂ φ)
    (g : A₁) {s : A₁} (hs : s ∈ S₁)
    {h : A₁} (hh : h ∈ AddSubgroup.closure (abelianCayleyTSet S₁ (2 • s))) :
    cayleyStepFun φ (g + h) s = cayleyStepFun φ g s :=
  hφ.cayleyStepFun_add_of_mem_sup_zmultiples hS₁ hS₂ g hs (AddSubgroup.mem_sup_left hh)

end OrderFour

end Papers.arxiv_2609_09563
