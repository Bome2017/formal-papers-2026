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
import Papers.arxiv_2609_09563.ChromIso
import Papers.arxiv_2609_09563.Preliminaries

/-!
# Characterization of CCA and Strongly CCA Abelian Cayley Graphs

This module characterizes Colour-preserving Automorphism (CCA) rigidity and strong CCA rigidity
for connected symmetric abelian Cayley graphs $\mathrm{Cay}(G; S)$, and classifies the
2-generated non-CCA connected abelian Cayley graphs:

* **Characterization of CCA and strongly CCA abelian Cayley graphs**:
  `SimpleGraph.tfae_isCCA_isStronglyCCA_index_le_two` (with companion iff theorems
  `SimpleGraph.isCCA_iff_isStronglyCCA`,
  `SimpleGraph.isCCA_iff_forall_index_abelianCayleyTSet_le_two`, and
  `SimpleGraph.isStronglyCCA_iff_forall_index_abelianCayleyTSet_le_two`) proves that for any
  connected symmetric abelian Cayley graph $\mathrm{Cay}(G; S)$, CCA, strong CCA, and the
  index condition $|G : \langle T(S, 2s) \rangle| \le 2$ (measured via `ENat.card` on the
  quotient) for all $s \in S$ of additive order $4$ are equivalent.
* **Affine rigidity of chromatic isomorphisms between two graphs**:
  `SimpleGraph.tfae_forall_isChromaticIso_isAffineBijection` proves that if two connected
  symmetric abelian Cayley graphs are chromatically isomorphic, then every chromatic isomorphism
  between them is affine if and only if the index-$2$ condition holds on either graph.
* **Unique 2-generated non-CCA connected abelian Cayley graph**:
  `SimpleGraph.not_isCCA_two_gen_iff` proves that for a 2-generated abelian group
  $G = \langle a, b \rangle$, $\mathrm{Cay}(G; \{\pm a, \pm b\})$ fails to be CCA if and only if
  $G \simeq_+ \mathbb{Z}_4 \times \mathbb{Z}_2$ and both $a$ and $b$ have additive order $4$.

## Main declarations

* `SimpleGraph.tfae_isCCA_isStronglyCCA_index_le_two`
* `SimpleGraph.isCCA_iff_isStronglyCCA`
* `SimpleGraph.isCCA_iff_forall_index_abelianCayleyTSet_le_two`
* `SimpleGraph.isStronglyCCA_iff_forall_index_abelianCayleyTSet_le_two`
* `SimpleGraph.tfae_forall_isChromaticIso_isAffineBijection`
* `SimpleGraph.not_isCCA_two_gen_iff`

## Source correspondence

Corresponds to Section 1 (Theorem 1.6 `\label{Tcharacterization}`, Corollary 1.8
`\label{AllIsoAff}`, Corollary 1.9 `\label{2genAbelNotCCA}`) and Section 3 (Proofs of
`\label{Tcharacterization}` and `\label{2genAbelNotCCA}`) of Shirin Alimirzaei and Dave Witte
Morris, *Isomorphisms of abelian Cayley graphs with their natural edge-colouring*
(`arXiv:2609.09563`).
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2609_09563

open SimpleGraph

section Characterization

universe u

private lemma addOrderOf_eq_four_of_nsmul {G : Type u} [AddGroup G] {x : G}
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

private lemma two_nsmul_ne_zero_of_addOrderOf_eq_four {G : Type u} [AddGroup G] {x : G}
    (hx : addOrderOf x = 4) : 2 • x ≠ 0 := by
  intro h
  have hdvd : addOrderOf x ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
  rw [hx] at hdvd
  revert hdvd
  decide

private lemma two_nsmul_neg_of_addOrderOf_eq_four {G : Type u} [AddGroup G] {x : G}
    (hx : addOrderOf x = 4) : 2 • (-x) = 2 • x := by
  rw [two_nsmul, ← neg_add_rev, ← two_nsmul]
  apply neg_eq_iff_add_eq_zero.mpr
  have h22 : 2 * 2 = 4 := rfl
  rw [← two_nsmul, ← mul_nsmul, h22, ← hx]
  exact addOrderOf_nsmul_eq_zero x

private lemma isCCA_to_isStronglyCCA {G : Type u} [AddCommGroup G] {S : Set G}
    (hS : -S = S) (hc : (addCayley S).Connected) (hCCA : IsCCA S) :
    IsStronglyCCA S := by
  rw [isStronglyCCA_iff]
  intro φ hφ
  obtain ⟨α, τ, hα, hcomp⟩ :=
    IsChromaticIso.exists_isColourPreservingAut_addEquiv hS hS hc hc φ hφ
  have hα_aff : IsAffineBijection α := isCCA_iff.mp hCCA α hα
  have hfun : (φ : G → G) = (τ : G → G) ∘ α := funext hcomp
  rw [hfun]
  exact (isAffineBijection_addEquiv τ).comp hα_aff

private lemma index_le_two_to_isCCA {G : Type u} [AddCommGroup G] {S : Set G}
    (hS : -S = S) (hc : (addCayley S).Connected)
    (hidx : ∀ s ∈ S, addOrderOf s = 4 →
      ENat.card (G ⧸ AddSubgroup.closure (abelianCayleyTSet S (2 • s))) ≤ 2) :
    IsCCA S := by
  by_contra hnot
  rw [isCCA_iff] at hnot
  push Not at hnot
  obtain ⟨φ, hφ_col, hnot_aff⟩ := hnot
  have hφ : IsChromaticIso S S φ := hφ_col.isChromaticIso
  have hnot_const : ¬ ∀ a b : G, ∀ s ∈ S, cayleyStepFun φ a s = cayleyStepFun φ b s :=
    mt (isAffineBijection_iff_cayleyStepFun_const hc φ).mpr hnot_aff
  push Not at hnot_const
  obtain ⟨a, b, s, hs, hab⟩ := hnot_const
  obtain ⟨g, t, ht, hg_eq, hgt_ne⟩ := exists_and_not_add_of_connected hS hc
    (P := fun x : G ↦ cayleyStepFun φ x s = cayleyStepFun φ a s) rfl (Ne.symm hab)
  have hneq : cayleyStepFun φ (g + t) s ≠ cayleyStepFun φ g s := by
    rw [hg_eq]
    exact hgt_ne
  obtain ⟨hs4, _, h2st, _, _, _, hneq_t⟩ :=
    hφ.order_four_of_cayleyStepFun_add_ne hS hS hs ht hneq
  let H := AddSubgroup.closure (abelianCayleyTSet S (2 • s))
  have hs_ne0 : (s : G ⧸ H) ≠ 0 := by
    intro hs0
    have hsH : s ∈ H := (QuotientAddGroup.eq_zero_iff s).mp hs0
    have hsH' : s ∈ AddSubgroup.closure (abelianCayleyTSet S (2 • t)) ⊔
        AddSubgroup.zmultiples t := by
      rw [← h2st]
      exact AddSubgroup.mem_sup_left hsH
    exact hneq_t (hφ.cayleyStepFun_add_of_mem_sup_zmultiples hS hS g ht hsH')
  have ht_ne0 : (t : G ⧸ H) ≠ 0 := by
    intro ht0
    have htH : t ∈ H := (QuotientAddGroup.eq_zero_iff t).mp ht0
    exact hneq (hφ.cayleyStepFun_add_of_mem_sup_zmultiples hS hS g hs
      (AddSubgroup.mem_sup_left htH))
  have hst_ne : (s : G ⧸ H) ≠ (t : G ⧸ H) := by
    intro hst
    have hdiff : -s + t ∈ H := QuotientAddGroup.eq.mp hst
    have ht_sup : t ∈ H ⊔ AddSubgroup.zmultiples s := by
      have ht_eq : (-s + t) + s = t := by
        rw [add_comm (-s) t, add_assoc, neg_add_cancel, add_zero]
      rw [← ht_eq]
      exact (H ⊔ AddSubgroup.zmultiples s).add_mem (AddSubgroup.mem_sup_left hdiff)
        (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples s))
    exact hneq (hφ.cayleyStepFun_add_of_mem_sup_zmultiples hS hS g hs ht_sup)
  let f : Fin 3 → G ⧸ H := fun i ↦ match i with
    | 0 => 0
    | 1 => (s : G ⧸ H)
    | 2 => (t : G ⧸ H)
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hs_ne0.symm
    · exact absurd hij ht_ne0.symm
    · exact absurd hij hs_ne0
    · rfl
    · exact absurd hij hst_ne
    · exact absurd hij ht_ne0
    · exact absurd hij hst_ne.symm
    · rfl
  have hle3 : (3 : ℕ∞) ≤ ENat.card (G ⧸ H) := by
    have h := ENat.card_le_card_of_injective hf_inj
    rwa [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h
  have hle2 : ENat.card (G ⧸ H) ≤ 2 := hidx s hs hs4
  have h32 : (3 : ℕ∞) ≤ 2 := hle3.trans hle2
  exact absurd h32 (by decide)

private lemma not_isCCA_of_index_gt_two {G : Type u} [AddCommGroup G] {S : Set G}
    (hS : -S = S) {s : G} (hs : s ∈ S) (hs4 : addOrderOf s = 4)
    (hgt : ¬ ENat.card (G ⧸ AddSubgroup.closure (abelianCayleyTSet S (2 • s))) ≤ 2) :
    ¬ IsCCA S := by
  classical
  let H := AddSubgroup.closure (abelianCayleyTSet S (2 • s))
  have h4s : 4 • s = 0 := by
    rw [← hs4]
    exact addOrderOf_nsmul_eq_zero s
  have h2s_ne : 2 • s ≠ 0 := two_nsmul_ne_zero_of_addOrderOf_eq_four hs4
  have h2s_mem : 2 • s ∈ H := two_nsmul_mem_closure_abelianCayleyTSet hs
  let f : G → G := fun x ↦ if x ∈ H then x + 2 • s else x
  have hf_mem : ∀ {x : G}, x ∈ H → f x = x + 2 • s := fun hx ↦
    ite_eq_left_iff.mpr fun h ↦ absurd hx h
  have hf_notMem : ∀ {x : G}, x ∉ H → f x = x := fun hx ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h hx
  have hf_mem_iff : ∀ x : G, x + 2 • s ∈ H ↔ x ∈ H := fun x ↦
    H.add_mem_cancel_right h2s_mem
  have hf_invol : ∀ x : G, f (f x) = x := by
    intro x
    by_cases hx : x ∈ H
    · have hx2 : x + 2 • s ∈ H := (hf_mem_iff x).mpr hx
      rw [hf_mem hx, hf_mem hx2, add_assoc, ← add_nsmul]
      have h4 : 2 + 2 = 4 := rfl
      rw [h4, h4s, add_zero]
    · rw [hf_notMem hx, hf_notMem hx]
  have hf_step : ∀ g : G, ∀ t ∈ S, f (g + t) = f g + t ∨ f (g + t) = f g - t := by
    intro g t ht
    by_cases hg : g ∈ H <;> by_cases hgt_mem : g + t ∈ H
    · left
      rw [hf_mem hgt_mem, hf_mem hg, add_right_comm]
    · right
      have ht_not : t ∉ H := fun htH ↦ hgt_mem (H.add_mem hg htH)
      have h2t_eq : 2 • t = 2 • s := by
        by_contra hne
        exact ht_not (AddSubgroup.subset_closure (mem_abelianCayleyTSet_iff.mpr (Or.inl ⟨ht, hne⟩)))
      rw [hf_notMem hgt_mem, hf_mem hg, ← h2t_eq, two_nsmul, add_sub_assoc, add_sub_cancel_right]
    · right
      have ht_not : t ∉ H := fun htH ↦ hg (by simpa using H.sub_mem hgt_mem htH)
      have h2t_eq : 2 • t = 2 • s := by
        by_contra hne
        exact ht_not (AddSubgroup.subset_closure (mem_abelianCayleyTSet_iff.mpr (Or.inl ⟨ht, hne⟩)))
      have h4t : 4 • t = 0 := by
        have h22 : 2 * 2 = 4 := rfl
        rw [← h22, mul_nsmul, h2t_eq, ← mul_nsmul, h22]
        exact h4s
      have h3t : t + 2 • t = -t := by
        apply eq_neg_of_add_eq_zero_left
        have h121 : t + (2 • t + t) = 4 • t := by
          have h121' : (1 + (2 + 1)) • t = t + (2 • t + t) := by
            rw [add_nsmul, add_nsmul, one_nsmul]
          exact h121'.symm
        rw [add_assoc, h121]
        exact h4t
      rw [hf_mem hgt_mem, hf_notMem hg, ← h2t_eq, add_assoc, h3t, sub_eq_add_neg]
    · left
      rw [hf_notMem hgt_mem, hf_notMem hg]
  have hadj_fwd : ∀ a b : G, (addCayley S).Adj a b → (addCayley S).Adj (f a) (f b) := by
    intro a b hadj
    obtain ⟨hne, ht⟩ := (addCayley_adj_of_neg_eq hS).mp hadj
    set t : G := -a + b
    have hab : a + t = b := add_neg_cancel_left a b
    rw [addCayley_adj_of_neg_eq hS]
    refine ⟨fun heq ↦ hne ?_, ?_⟩
    · have := congrArg f heq
      rwa [hf_invol, hf_invol] at this
    · have hdiff : -f a + f b = f (a + t) - f a := by
        rw [hab, neg_add_eq_sub]
      rw [hdiff]
      rcases hf_step a t ht with h1 | h1
      · rw [h1, add_sub_cancel_left]
        exact ht
      · rw [h1, sub_sub_cancel_left]
        exact (neg_eq_self_iff_forall_neg_mem.mp hS) t ht
  let φ : addCayley S ≃g addCayley S :=
    { toFun := f
      invFun := f
      left_inv := hf_invol
      right_inv := hf_invol
      map_rel_iff' := fun {a b} ↦
        ⟨fun h ↦ by simpa [hf_invol] using hadj_fwd (f a) (f b) h, hadj_fwd a b⟩ }
  have hφ_col : IsColourPreservingAut S φ :=
    isColourPreservingAut_iff.mpr fun g t ht ↦ hf_step g t ht
  have hfix : {x : G | φ x = x} = (H : Set G)ᶜ := by
    ext x
    change f x = x ↔ x ∉ H
    by_cases hx : x ∈ H
    · refine ⟨fun hfx ↦ ?_, fun hnx ↦ absurd hx hnx⟩
      rw [hf_mem hx] at hfx
      exact absurd (by simpa using hfx) h2s_ne
    · exact ⟨fun _ ↦ hx, fun _ ↦ hf_notMem hx⟩
  have hne_fix : {x : G | φ x = x}.Nonempty := by
    rw [hfix]
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h_empty
    have hsub : Subsingleton (G ⧸ H) := ⟨fun q₁ q₂ ↦ by
      induction q₁ using QuotientAddGroup.induction_on with
      | H x =>
        induction q₂ using QuotientAddGroup.induction_on with
        | H y => exact QuotientAddGroup.eq.mpr (show -x + y ∈ (H : Set G) by rw [h_empty]; trivial)⟩
    have hle1 : ENat.card (G ⧸ H) ≤ 1 := (ENat.card_le_one_iff_subsingleton (G ⧸ H)).mpr hsub
    exact hgt (hle1.trans (by decide))
  have hnot_aff : ¬ IsAffineBijection (φ : G → G) := by
    intro haff
    obtain ⟨K, h, hcoset⟩ := IsAffineBijection.fixedPoints_eq_coset haff hne_fix
    rw [hfix] at hcoset
    obtain ⟨henat, _, _⟩ := index_eq_two_of_compl_eq_coset hcoset
    exact hgt (le_of_eq henat)
  intro hCCA
  exact hnot_aff (isCCA_iff.mp hCCA φ hφ_col)

/-- For a connected symmetric abelian Cayley graph $\mathrm{Cay}(G; S)$, being CCA, being
strongly CCA, and having $|G : \langle T(S, 2s) \rangle| \le 2$ (measured via `ENat.card` on
$G / \langle T(S, 2s) \rangle$) for every $s \in S$ of additive order $4$ are equivalent. -/
theorem tfae_isCCA_isStronglyCCA_index_le_two {G : Type u} [AddCommGroup G]
    {S : Set G} (hS : -S = S) (hc : (addCayley S).Connected) :
    List.TFAE [
      IsCCA S,
      IsStronglyCCA S,
      ∀ s ∈ S, addOrderOf s = 4 →
        ENat.card (G ⧸ AddSubgroup.closure (abelianCayleyTSet S (2 • s))) ≤ 2] := by
  tfae_have 1 → 2 := isCCA_to_isStronglyCCA hS hc
  tfae_have 2 → 1 := IsStronglyCCA.isCCA
  tfae_have 3 → 1 := index_le_two_to_isCCA hS hc
  tfae_have 1 → 3 := by
    intro hCCA s hs hs4
    by_contra hgt
    exact not_isCCA_of_index_gt_two hS hs hs4 hgt hCCA
  tfae_finish

/-- A connected symmetric abelian Cayley graph is CCA if and only if it is strongly CCA. -/
theorem isCCA_iff_isStronglyCCA {G : Type u} [AddCommGroup G]
    {S : Set G} (hS : -S = S) (hc : (addCayley S).Connected) :
    IsCCA S ↔ IsStronglyCCA S :=
  (tfae_isCCA_isStronglyCCA_index_le_two hS hc).out 1 2

/-- A connected symmetric abelian Cayley graph $\mathrm{Cay}(G; S)$ is CCA if and only if
$|G : \langle T(S, 2s) \rangle| \le 2$ for every $s \in S$ of additive order $4$. -/
theorem isCCA_iff_forall_index_abelianCayleyTSet_le_two {G : Type u} [AddCommGroup G]
    {S : Set G} (hS : -S = S) (hc : (addCayley S).Connected) :
    IsCCA S ↔ ∀ s ∈ S, addOrderOf s = 4 →
      ENat.card (G ⧸ AddSubgroup.closure (abelianCayleyTSet S (2 • s))) ≤ 2 :=
  (tfae_isCCA_isStronglyCCA_index_le_two hS hc).out 1 3

/-- A connected symmetric abelian Cayley graph $\mathrm{Cay}(G; S)$ is strongly CCA if and only if
$|G : \langle T(S, 2s) \rangle| \le 2$ for every $s \in S$ of additive order $4$. -/
theorem isStronglyCCA_iff_forall_index_abelianCayleyTSet_le_two {G : Type u} [AddCommGroup G]
    {S : Set G} (hS : -S = S) (hc : (addCayley S).Connected) :
    IsStronglyCCA S ↔ ∀ s ∈ S, addOrderOf s = 4 →
      ENat.card (G ⧸ AddSubgroup.closure (abelianCayleyTSet S (2 • s))) ≤ 2 :=
  (tfae_isCCA_isStronglyCCA_index_le_two hS hc).out 2 3

end Characterization

section ChromaticRigidTwoGraphs

universe u₁ u₂

/-- If two connected symmetric abelian Cayley graphs $\mathrm{Cay}(G_1; S_1)$ and
$\mathrm{Cay}(G_2; S_2)$ are chromatically isomorphic, then every chromatic isomorphism between
them is an affine bijection if and only if $|G_1 : \langle T(S_1, 2s) \rangle| \le 2$ for all
$s \in S_1$ of additive order $4$, if and only if $|G_2 : \langle T(S_2, 2t) \rangle| \le 2$ for
all $t \in S_2$ of additive order $4$. -/
theorem tfae_forall_isChromaticIso_isAffineBijection
    {G₁ : Type u₁} {G₂ : Type u₂} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂}
    (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    (hc₁ : (addCayley S₁).Connected) (hc₂ : (addCayley S₂).Connected)
    (hiso : ∃ φ₀ : addCayley S₁ ≃g addCayley S₂, IsChromaticIso S₁ S₂ φ₀) :
    List.TFAE [
      ∀ φ : addCayley S₁ ≃g addCayley S₂,
        IsChromaticIso S₁ S₂ φ → IsAffineBijection φ,
      ∀ s ∈ S₁, addOrderOf s = 4 →
        ENat.card (G₁ ⧸ AddSubgroup.closure (abelianCayleyTSet S₁ (2 • s))) ≤ 2,
      ∀ t ∈ S₂, addOrderOf t = 4 →
        ENat.card (G₂ ⧸ AddSubgroup.closure (abelianCayleyTSet S₂ (2 • t))) ≤ 2] := by
  rcases hiso with ⟨φ₀, hφ₀⟩
  have h1_iff_str1 :
      (∀ φ : addCayley S₁ ≃g addCayley S₂,
        IsChromaticIso S₁ S₂ φ → IsAffineBijection φ) ↔ IsStronglyCCA S₁ := by
    constructor
    · intro hall
      rw [isStronglyCCA_iff]
      intro α hα
      have hφ₀_aff : IsAffineBijection (φ₀ : G₁ → G₂) := hall φ₀ hφ₀
      have hψ_aff : IsAffineBijection ((α.trans φ₀ : addCayley S₁ ≃g addCayley S₂) :
          G₁ → G₂) := hall (α.trans φ₀) (hφ₀.comp hα)
      have hfun : (α : G₁ → G₁) = (φ₀.toEquiv).symm ∘ (α.trans φ₀) := by
        ext x
        change α x = φ₀.symm (φ₀ (α x))
        exact (φ₀.symm_apply_apply (α x)).symm
      rw [hfun]
      exact (IsAffineBijection.symm_of_equiv hφ₀_aff).comp hψ_aff
    · intro hstr φ hφ
      obtain ⟨α, τ, hα, hcomp⟩ :=
        IsChromaticIso.exists_isColourPreservingAut_addEquiv hS₁ hS₂ hc₁ hc₂ φ hφ
      have hα_aff : IsAffineBijection α := hstr.isCCA α hα
      have hfun : (φ : G₁ → G₂) = (τ : G₁ → G₂) ∘ α := funext hcomp
      rw [hfun]
      exact (isAffineBijection_addEquiv τ).comp hα_aff
  have h1_iff_str2 :
      (∀ φ : addCayley S₁ ≃g addCayley S₂,
        IsChromaticIso S₁ S₂ φ → IsAffineBijection φ) ↔ IsStronglyCCA S₂ := by
    constructor
    · intro hall
      rw [isStronglyCCA_iff]
      intro β hβ
      have hφ₀_aff : IsAffineBijection (φ₀ : G₁ → G₂) := hall φ₀ hφ₀
      have hψ_aff : IsAffineBijection ((φ₀.trans β : addCayley S₁ ≃g addCayley S₂) :
          G₁ → G₂) := hall (φ₀.trans β) (hβ.comp hφ₀)
      have hfun : (β : G₂ → G₂) = (φ₀.trans β) ∘ (φ₀.toEquiv).symm := by
        ext y
        change β y = β (φ₀ (φ₀.symm y))
        rw [φ₀.apply_symm_apply]
      rw [hfun]
      exact hψ_aff.comp (IsAffineBijection.symm_of_equiv hφ₀_aff)
    · intro hstr φ hφ
      obtain ⟨α', τ', hα', _, hcomp⟩ :=
        IsChromaticIso.exists_addEquiv_isColourPreservingAut hS₁ hS₂ hc₁ hc₂ φ hφ
      have hα'_aff : IsAffineBijection α' := hstr.isCCA α' hα'
      have hfun : (φ : G₁ → G₂) = (α' : G₂ → G₂) ∘ τ' := funext hcomp
      rw [hfun]
      exact hα'_aff.comp (isAffineBijection_addEquiv τ')
  tfae_have 1 ↔ 2 :=
    h1_iff_str1.trans (isStronglyCCA_iff_forall_index_abelianCayleyTSet_le_two hS₁ hc₁)
  tfae_have 1 ↔ 3 :=
    h1_iff_str2.trans (isStronglyCCA_iff_forall_index_abelianCayleyTSet_le_two hS₂ hc₂)
  tfae_finish

end ChromaticRigidTwoGraphs

section TwoGenerated

universe u

private lemma symmetric_pm_pair {G : Type u} [AddGroup G] (a b : G) :
    -({a, -a, b, -b} : Set G) = {a, -a, b, -b} := by
  ext x
  simp only [Set.mem_neg, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inr (Or.inl (neg_eq_iff_eq_neg.mp h))
    · exact Or.inl (by rw [← neg_neg x, h, neg_neg])
    · exact Or.inr (Or.inr (Or.inr (neg_eq_iff_eq_neg.mp h)))
    · exact Or.inr (Or.inr (Or.inl (by rw [← neg_neg x, h, neg_neg])))
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (neg_neg a)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl (neg_neg b)))

private lemma addCayley_connected_pm_pair {G : Type u} [AddGroup G] {a b : G}
    (hgen : AddSubgroup.closure ({a, b} : Set G) = ⊤) :
    (addCayley ({a, -a, b, -b} : Set G)).Connected := by
  rw [addCayley_connected_iff, eq_top_iff, ← hgen, AddSubgroup.closure_le]
  intro x hx
  rcases hx with rfl | rfl
  · exact AddSubgroup.subset_closure (by simp)
  · exact AddSubgroup.subset_closure (by simp)

private lemma enatCard_quotient_le_two_of_two_nsmul_mem {G : Type u} [AddCommGroup G]
    {a b : G} (hgen : AddSubgroup.closure ({a, b} : Set G) = ⊤)
    {H : AddSubgroup G} (h2a : 2 • a ∈ H)
    (hsplit : b ∈ H ∨ b ∈ AddSubgroup.zmultiples a) :
    ENat.card (G ⧸ H) ≤ 2 := by
  have h2qa : (a : G ⧸ H) + (a : G ⧸ H) = 0 := by
    rw [← QuotientAddGroup.mk_add, ← two_nsmul]
    exact (QuotientAddGroup.eq_zero_iff (2 • a)).mpr h2a
  have hq_cases : ∀ q : G ⧸ H, q = 0 ∨ q = (a : G ⧸ H) := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H g =>
      rcases hsplit with hb | hb
      · have hg : g ∈ AddSubgroup.closure ({a, b} : Set G) := hgen ▸ AddSubgroup.mem_top g
        induction hg using AddSubgroup.closure_induction with
        | mem x hx =>
          rcases hx with hxa | hxb
          · rw [hxa]; exact Or.inr rfl
          · rw [hxb]; exact Or.inl ((QuotientAddGroup.eq_zero_iff b).mpr hb)
        | zero => exact Or.inl (QuotientAddGroup.mk_zero H)
        | add x y _ _ ihx ihy =>
          rw [QuotientAddGroup.mk_add]
          rcases ihx with hx0 | hxa <;> rcases ihy with hy0 | hya
          · exact Or.inl (by rw [hx0, hy0, add_zero])
          · exact Or.inr (by rw [hx0, hya, zero_add])
          · exact Or.inr (by rw [hxa, hy0, add_zero])
          · exact Or.inl (by rw [hxa, hya, h2qa])
        | neg x _ ihx =>
          rw [QuotientAddGroup.mk_neg]
          rcases ihx with hx0 | hxa
          · exact Or.inl (by rw [hx0, neg_zero])
          · exact Or.inr (by rw [hxa]; exact neg_eq_iff_add_eq_zero.mpr h2qa)
      · have htop : AddSubgroup.zmultiples a = ⊤ := by
          rw [eq_top_iff, ← hgen, AddSubgroup.closure_le]
          intro x hx
          rcases hx with hxa | hxb
          · rw [hxa]; exact AddSubgroup.mem_zmultiples a
          · rw [hxb]; exact hb
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (htop ▸ AddSubgroup.mem_top g)
        change k • a = g at hk
        rw [← hk]
        have hmk : ((k • a : G) : G ⧸ H) = k • (a : G ⧸ H) :=
          map_zsmul (QuotientAddGroup.mk' H) k a
        rw [hmk]
        have h2z : (2 : ℤ) • (a : G ⧸ H) = 0 := by
          rw [two_zsmul]
          exact h2qa
        rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · left
          rw [← two_mul m, mul_comm 2 m, mul_zsmul, h2z, smul_zero]
        · right
          rw [add_zsmul, one_zsmul, mul_comm 2 m, mul_zsmul, h2z, smul_zero, zero_add]
  let f : Bool → G ⧸ H := fun c ↦ if c then (a : G ⧸ H) else 0
  have hf : Function.Surjective f := fun q ↦ by
    rcases hq_cases q with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  let _ : Finite (G ⧸ H) := Finite.of_surjective f hf
  rw [ENat.card_eq_coe_natCard]
  have hcard : Nat.card (G ⧸ H) ≤ 2 := by
    have hle := Nat.card_le_card_of_surjective f hf
    simpa using hle
  exact_mod_cast hcard

private lemma two_gen_iso_zmod4_zmod2_of_order4 {G : Type u} [AddCommGroup G] {a b : G}
    (hgen : AddSubgroup.closure ({a, b} : Set G) = ⊤) (ha4 : addOrderOf a = 4)
    (hgt : ¬ ENat.card (G ⧸
      AddSubgroup.closure (abelianCayleyTSet ({a, -a, b, -b} : Set G) (2 • a))) ≤ 2) :
    Nonempty (G ≃+ ZMod 4 × ZMod 2) ∧ addOrderOf a = 4 ∧ addOrderOf b = 4 := by
  let S : Set G := {a, -a, b, -b}
  let H := AddSubgroup.closure (abelianCayleyTSet S (2 • a))
  have haS : a ∈ S := by simp [S]
  have hbS : b ∈ S := by simp [S]
  have h2a_mem : 2 • a ∈ H := two_nsmul_mem_closure_abelianCayleyTSet haS
  have h4a : 4 • a = 0 := by
    rw [← ha4]
    exact addOrderOf_nsmul_eq_zero a
  have h2a_ne : 2 • a ≠ 0 := two_nsmul_ne_zero_of_addOrderOf_eq_four ha4
  have h2ab : 2 • a = 2 • b := by
    by_contra hne
    have hbH : b ∈ H :=
      AddSubgroup.subset_closure (mem_abelianCayleyTSet_iff.mpr (Or.inl ⟨hbS, Ne.symm hne⟩))
    exact hgt (enatCard_quotient_le_two_of_two_nsmul_mem hgen h2a_mem (Or.inl hbH))
  have h4b : 4 • b = 0 := by
    have h22 : 2 * 2 = 4 := rfl
    rw [← h22, mul_nsmul, ← h2ab, ← mul_nsmul, h22]
    exact h4a
  have h2b_ne : 2 • b ≠ 0 := by
    rw [← h2ab]
    exact h2a_ne
  have hb4 : addOrderOf b = 4 := addOrderOf_eq_four_of_nsmul h4b h2b_ne
  have hb_not_mem : b ∉ AddSubgroup.zmultiples a := fun hb_mem ↦
    hgt (enatCard_quotient_le_two_of_two_nsmul_mem hgen h2a_mem (Or.inr hb_mem))
  have h4a_z : (zmultiplesHom G a) (4 : ℕ) = 0 := by
    change ((4 : ℕ) : ℤ) • a = 0
    rw [natCast_zsmul]
    exact h4a
  have h2ba_z : (zmultiplesHom G (b - a)) (2 : ℕ) = 0 := by
    change ((2 : ℕ) : ℤ) • (b - a) = 0
    rw [natCast_zsmul, smul_sub, ← h2ab, sub_self]
  let f₁ : ZMod 4 →+ G := ZMod.lift 4 ⟨zmultiplesHom G a, h4a_z⟩
  let f₂ : ZMod 2 →+ G := ZMod.lift 2 ⟨zmultiplesHom G (b - a), h2ba_z⟩
  have hf₁1 : f₁ 1 = a := by
    have h := ZMod.lift_coe 4 ⟨zmultiplesHom G a, h4a_z⟩ 1
    simpa [f₁] using h
  have hf₂1 : f₂ 1 = b - a := by
    have h := ZMod.lift_coe 2 ⟨zmultiplesHom G (b - a), h2ba_z⟩ 1
    simpa [f₂] using h
  let ψ : ZMod 4 × ZMod 2 →+ G := f₁.coprod f₂
  have hψ10 : ψ (1, 0) = a := by
    rw [AddMonoidHom.coprod_apply, hf₁1, map_zero, add_zero]
  have hψ11 : ψ (1, 1) = b := by
    rw [AddMonoidHom.coprod_apply, hf₁1, hf₂1, add_sub_cancel]
  have hsurj : Function.Surjective ψ := by
    have hrange : ψ.range = ⊤ := by
      rw [eq_top_iff, ← hgen, AddSubgroup.closure_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact ⟨(1, 0), hψ10⟩
      · exact ⟨(1, 1), hψ11⟩
    intro g
    have hg : g ∈ ψ.range := hrange ▸ AddSubgroup.mem_top g
    exact hg
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, v⟩ hp
    have hu_val : f₁ u = u.val • a := by
      have hcast : ((u.val : ℤ) : ZMod 4) = u := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      nth_rw 1 [← hcast]
      dsimp only [f₁]
      rw [ZMod.lift_coe 4 ⟨zmultiplesHom G a, h4a_z⟩ u.val]
      exact natCast_zsmul a u.val
    have hv_cases : v = 0 ∨ v = 1 := by
      have hlt : v.val < 2 := ZMod.val_lt v
      have h01 : v.val = 0 ∨ v.val = 1 := by omega
      rcases h01 with h0 | h1
      · left; rw [← ZMod.natCast_zmod_val v, h0, Nat.cast_zero]
      · right; rw [← ZMod.natCast_zmod_val v, h1, Nat.cast_one]
    rw [AddMonoidHom.coprod_apply] at hp
    rcases hv_cases with rfl | rfl
    · rw [map_zero, add_zero, hu_val] at hp
      have hdvd : addOrderOf a ∣ u.val := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hp
      rw [ha4] at hdvd
      have hlt : u.val < 4 := ZMod.val_lt u
      have hu0 : u.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      have hu : u = 0 := by rw [← ZMod.natCast_zmod_val u, hu0, Nat.cast_zero]
      rw [hu]
      rfl
    · rw [hf₂1, hu_val] at hp
      exfalso
      apply hb_not_mem
      have hb_eq : b = a - u.val • a := by
        have hba : b - a = -(u.val • a) := eq_neg_of_add_eq_zero_right hp
        rw [← sub_add_cancel b a, hba, neg_add_eq_sub]
      rw [hb_eq]
      exact (AddSubgroup.zmultiples a).sub_mem (AddSubgroup.mem_zmultiples a)
        ⟨(u.val : ℤ), natCast_zsmul a u.val⟩
  let e : ZMod 4 × ZMod 2 ≃+ G := AddEquiv.ofBijective ψ ⟨hinj, hsurj⟩
  exact ⟨⟨e.symm⟩, ha4, hb4⟩

/-- For a 2-generated abelian group $G = \langle a, b \rangle$, the symmetric Cayley graph
$\mathrm{Cay}(G; \{\pm a, \pm b\})$ is not CCA if and only if
$G \simeq_+ \mathbb{Z}_4 \times \mathbb{Z}_2$ and both $a$ and $b$ have additive order $4$.
(Here `{a, b}` need not have distinct elements, since both sides fail when `a = b`.) -/
theorem not_isCCA_two_gen_iff {G : Type u} [AddCommGroup G] {a b : G}
    (hgen : AddSubgroup.closure ({a, b} : Set G) = ⊤) :
    ¬ IsCCA ({a, -a, b, -b} : Set G) ↔
      Nonempty (G ≃+ ZMod 4 × ZMod 2) ∧ addOrderOf a = 4 ∧ addOrderOf b = 4 := by
  let S : Set G := {a, -a, b, -b}
  have hS : -S = S := symmetric_pm_pair a b
  have hc : (addCayley S).Connected := addCayley_connected_pm_pair hgen
  rw [isCCA_iff_forall_index_abelianCayleyTSet_le_two hS hc]
  constructor
  · intro hnot
    push Not at hnot
    obtain ⟨s, hsS, hs4, hgt⟩ := hnot
    have hS_swap : ({b, -b, a, -a} : Set G) = S := by
      ext x
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hgen_swap : AddSubgroup.closure ({b, a} : Set G) = ⊤ := by
      rwa [Set.pair_comm]
    rcases hsS with hsa | hsna | hsb | hsnb
    · rw [hsa] at hs4 hgt
      exact two_gen_iso_zmod4_zmod2_of_order4 hgen hs4 (not_le_of_gt hgt)
    · rw [hsna] at hs4 hgt
      have ha4 : addOrderOf a = 4 := by rwa [addOrderOf_neg] at hs4
      rw [two_nsmul_neg_of_addOrderOf_eq_four ha4] at hgt
      exact two_gen_iso_zmod4_zmod2_of_order4 hgen ha4 (not_le_of_gt hgt)
    · rw [hsb] at hs4 hgt
      rw [← hS_swap] at hgt
      obtain ⟨hiso, hb4, ha4⟩ := two_gen_iso_zmod4_zmod2_of_order4 hgen_swap hs4 (not_le_of_gt hgt)
      exact ⟨hiso, ha4, hb4⟩
    · rw [hsnb] at hs4 hgt
      have hb4 : addOrderOf b = 4 := by rwa [addOrderOf_neg] at hs4
      rw [two_nsmul_neg_of_addOrderOf_eq_four hb4, ← hS_swap] at hgt
      obtain ⟨hiso, hb4', ha4⟩ := two_gen_iso_zmod4_zmod2_of_order4 hgen_swap hb4 (not_le_of_gt hgt)
      exact ⟨hiso, ha4, hb4'⟩
  · rintro ⟨⟨e⟩, ha4, hb4⟩ hall
    have hz_two : ∀ x : ZMod 4 × ZMod 2, 4 • x = 0 → 2 • x ≠ 0 → 2 • x = (2, 0) := by
      decide
    have h2_eq : ∀ t ∈ S, 2 • t = 2 • a := by
      intro t ht
      have ht4 : addOrderOf t = 4 := by
        rcases ht with rfl | rfl | rfl | rfl
        · exact ha4
        · rwa [addOrderOf_neg]
        · exact hb4
        · rwa [addOrderOf_neg]
      have h4t : 4 • t = 0 := by rw [← ht4]; exact addOrderOf_nsmul_eq_zero t
      have h2t_ne : 2 • t ≠ 0 := two_nsmul_ne_zero_of_addOrderOf_eq_four ht4
      have h4a : 4 • a = 0 := by rw [← ha4]; exact addOrderOf_nsmul_eq_zero a
      have h2a_ne : 2 • a ≠ 0 := two_nsmul_ne_zero_of_addOrderOf_eq_four ha4
      have het : 2 • e t = (2, 0) := by
        refine hz_two (e t) ?_ ?_
        · rw [← map_nsmul, h4t, map_zero]
        · intro h
          apply h2t_ne
          exact e.injective (by rw [map_nsmul, h, map_zero])
      have hea : 2 • e a = (2, 0) := by
        refine hz_two (e a) ?_ ?_
        · rw [← map_nsmul, h4a, map_zero]
        · intro h
          apply h2a_ne
          exact e.injective (by rw [map_nsmul, h, map_zero])
      exact e.injective (by rw [map_nsmul, map_nsmul, het, hea])
    let H := AddSubgroup.closure (abelianCayleyTSet S (2 • a))
    have htset : abelianCayleyTSet S (2 • a) = {2 • a} := by
      ext t
      rw [mem_abelianCayleyTSet_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨htS, hne⟩ | rfl)
        · exact absurd (h2_eq t htS) hne
        · rfl
      · intro h
        exact Or.inr h
    have hH_eq : H = AddSubgroup.zmultiples (2 • a) := by
      dsimp only [H]
      rw [htset, ← AddSubgroup.zmultiples_eq_closure]
    have hord2a : addOrderOf (2 • a) = 2 := by
      have h4a : 4 • a = 0 := by rw [← ha4]; exact addOrderOf_nsmul_eq_zero a
      have h2_2a : 2 • (2 • a) = 0 := by rw [← mul_nsmul]; exact h4a
      have h2a_ne : 2 • a ≠ 0 := two_nsmul_ne_zero_of_addOrderOf_eq_four ha4
      have hdvd2 : addOrderOf (2 • a) ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2_2a
      have hpos : 0 < addOrderOf (2 • a) := Nat.pos_of_dvd_of_pos hdvd2 (by decide)
      have hle2 : addOrderOf (2 • a) ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
      have hne1 : addOrderOf (2 • a) ≠ 1 := by
        intro h1
        have h0 := addOrderOf_nsmul_eq_zero (2 • a)
        rw [h1, one_nsmul] at h0
        exact h2a_ne h0
      omega
    have hcardH : Nat.card H = 2 := by
      rw [hH_eq, Nat.card_zmultiples, hord2a]
    let _ : Finite G := Finite.of_equiv _ e.symm.toEquiv
    let _ : Finite (G ⧸ H) := Finite.of_surjective _ QuotientAddGroup.mk_surjective
    have hcardG : Nat.card G = 8 := by
      rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_prod,
        ZMod.card, ZMod.card]
    have hmul : Nat.card H * H.index = Nat.card G := AddSubgroup.card_mul_index H
    rw [hcardH, hcardG] at hmul
    have hidx4 : H.index = 4 := by omega
    have henat4 : ENat.card (G ⧸ H) = 4 := by
      rw [ENat.card_eq_coe_natCard, ← AddSubgroup.index_eq_card, hidx4]
      rfl
    have hle2 := hall a (by simp [S]) ha4
    change ENat.card (G ⧸ H) ≤ 2 at hle2
    rw [henat4] at hle2
    exact absurd hle2 (by decide)

end TwoGenerated

end Papers.arxiv_2609_09563
