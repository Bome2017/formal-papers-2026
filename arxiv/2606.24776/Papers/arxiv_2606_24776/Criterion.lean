module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixiang Xu, "A disproof of the uniform
   witness conjecture", arXiv:2606.24776, https://arxiv.org/abs/2606.24776. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24776.Defs

/-!
# Missing-Trace Extension Criterion for Uniform Witness Families

This module formalizes the missing-trace extension lemma (`hasForbiddenSubsetAt_extensionFamily`):
if `C` and `U` are disjoint finite sets and `𝒜 ⊆ 2^C` admits for every pattern `P ∈ 𝒜` a
proper subset `τ ⊂ P` satisfying `#P - #τ ≤ d + 1 - s`, `#τ ≤ s`, and having no pattern `Q ∈ 𝒜`
with `Q ∩ P = τ` and `#Q ≤ #τ + (d + 1 - s)`, then `extensionFamily d 𝒜 U` is a `(d + 1)`-uniform
`s`-witness family (`Finset.HasForbiddenSubsetAt s`).

## Main declarations

* `Papers.arxiv_2606_24776.card_le_add_one_of_criterion`: upper bound `#P ≤ d + 1` for every
  pattern `P ∈ 𝒜` satisfying the criterion hypothesis with `s ≤ d`.
* `Papers.arxiv_2606_24776.hasForbiddenSubsetAt_extensionFamily`: the extension criterion proving
  `(extensionFamily d 𝒜 U).HasForbiddenSubsetAt s`.
* `Papers.arxiv_2606_24776.sized_and_hasForbiddenSubsetAt_extensionFamily`: combined `(d + 1)`-
  uniformity and `s`-witness conclusion for `extensionFamily d 𝒜 U`.

## Source correspondence

From `uniform_witness_disproof.tex` (`arXiv:2606.24776`):

* Lemma `\label{lem:criterion}` (`uniform_witness_disproof.tex:197-216`):
  `card_le_add_one_of_criterion`, `hasForbiddenSubsetAt_extensionFamily`, and
  `sized_and_hasForbiddenSubsetAt_extensionFamily`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_24776

open Finset

/-- Every pattern `P` admitting a proper subset `τ ⊂ P` with `#P - #τ ≤ d + 1 - s` and `#τ ≤ s`
(for `s ≤ d`) automatically satisfies `#P ≤ d + 1`. -/
theorem card_le_add_one_of_criterion {α : Type*} {d s : ℕ} (hs : s ≤ d) {P τ : Finset α}
    (hτ : τ ⊂ P) (hdiff : #P - #τ ≤ d + 1 - s) (hτs : #τ ≤ s) :
    #P ≤ d + 1 := by
  have hlt : #τ < #P := Finset.card_lt_card hτ
  omega

/-- **Missing-Trace Extension Criterion**: if `Disjoint C U`, `∀ P ∈ 𝒜, P ⊆ C`, and every
`P ∈ 𝒜` has a proper subset `τ ⊂ P` with `#P - #τ ≤ d + 1 - s`, `#τ ≤ s`, and no `Q ∈ 𝒜`
satisfying `Q ∩ P = τ` and `#Q ≤ #τ + (d + 1 - s)`, then `extensionFamily d 𝒜 U` is an
`s`-witness family. -/
theorem hasForbiddenSubsetAt_extensionFamily {α : Type*} [DecidableEq α] {d s : ℕ}
    {C U : Finset α} (hCU : Disjoint C U) {𝒜 : Finset (Finset α)} (h𝒜 : ∀ P ∈ 𝒜, P ⊆ C)
    (hcert : ∀ P ∈ 𝒜, ∃ τ ⊂ P, #P - #τ ≤ d + 1 - s ∧ #τ ≤ s ∧
      ¬ ∃ Q ∈ 𝒜, Q ∩ P = τ ∧ #Q ≤ #τ + (d + 1 - s)) :
    (extensionFamily d 𝒜 U).HasForbiddenSubsetAt s := by
  rw [Finset.hasForbiddenSubsetAt_iff]
  intro F hF
  obtain ⟨P, hP, hPle, A, hA, rfl⟩ := mem_extensionFamily.mp hF
  obtain ⟨τ, hτssub, hdiff, hτs, hnoQ⟩ := hcert P hP
  have hτlt : #τ < #P := Finset.card_lt_card hτssub
  have hs : s ≤ d := by omega
  have hA_mem := Finset.mem_powersetCard.mp hA
  have hXle : s - #τ ≤ #A := by omega
  obtain ⟨X, hXA, hXcard⟩ := Finset.exists_subset_card_eq hXle
  have hPC : P ⊆ C := h𝒜 P hP
  have hτC : τ ⊆ C := hτssub.subset.trans hPC
  have hXU : X ⊆ U := hXA.trans hA_mem.1
  have hdisj_τX : Disjoint τ X := hCU.mono hτC hXU
  refine ⟨τ ∪ X, Finset.union_subset_union hτssub.subset hXA, ?_, fun F' hF' hFF' ↦ ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj_τX, hXcard]
    omega
  · obtain ⟨Q, hQ, hQle, A', hA', rfl⟩ := mem_extensionFamily.mp hF'
    have hA'_mem := Finset.mem_powersetCard.mp hA'
    have hQC : Q ⊆ C := h𝒜 Q hQ
    have hAU : A ⊆ U := hA_mem.1
    have hA'U : A' ⊆ U := hA'_mem.1
    obtain ⟨hPAC, hPAU⟩ := union_inter_of_subset_disjoint hCU hPC hAU
    obtain ⟨hQAC, hQAU⟩ := union_inter_of_subset_disjoint hCU hQC hA'U
    obtain ⟨hτXC, hτXU⟩ := union_inter_of_subset_disjoint hCU hτC hXU
    have hC_eq : ((P ∪ A) ∩ (Q ∪ A')) ∩ C = (τ ∪ X) ∩ C := congrArg (· ∩ C) hFF'
    have hU_eq : ((P ∪ A) ∩ (Q ∪ A')) ∩ U = (τ ∪ X) ∩ U := congrArg (· ∩ U) hFF'
    have hQP : Q ∩ P = τ := by
      rw [Finset.inter_inter_distrib_right, hPAC, hQAC, hτXC] at hC_eq
      rwa [Finset.inter_comm]
    have hAA' : A ∩ A' = X := by
      rwa [Finset.inter_inter_distrib_right, hPAU, hQAU, hτXU] at hU_eq
    have hXA' : X ⊆ A' := hAA' ▸ Finset.inter_subset_right
    have hcard_XA' : #X ≤ #A' := Finset.card_le_card hXA'
    have hQbound : #Q ≤ #τ + (d + 1 - s) := by
      rw [hXcard, hA'_mem.2] at hcard_XA'
      omega
    exact hnoQ ⟨Q, hQ, hQP, hQbound⟩

/-- Combined `(d + 1)`-uniformity and `s`-witness property for `extensionFamily d 𝒜 U` under the
extension criterion. -/
theorem sized_and_hasForbiddenSubsetAt_extensionFamily {α : Type*} [DecidableEq α] {d s : ℕ}
    {C U : Finset α} (hCU : Disjoint C U) {𝒜 : Finset (Finset α)} (h𝒜 : ∀ P ∈ 𝒜, P ⊆ C)
    (hcert : ∀ P ∈ 𝒜, ∃ τ ⊂ P, #P - #τ ≤ d + 1 - s ∧ #τ ≤ s ∧
      ¬ ∃ Q ∈ 𝒜, Q ∩ P = τ ∧ #Q ≤ #τ + (d + 1 - s)) :
    (extensionFamily d 𝒜 U : Set (Finset α)).Sized (d + 1) ∧
      (extensionFamily d 𝒜 U).HasForbiddenSubsetAt s :=
  ⟨sized_extensionFamily hCU h𝒜, hasForbiddenSubsetAt_extensionFamily hCU h𝒜 hcert⟩

end Papers.arxiv_2606_24776
