module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Paul Zerafa, "A tris of perfect
   matchings in bridgeless claw-free cubic graphs", arXiv:2609.28118,
   https://arxiv.org/abs/2609.28118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28118.Constructions
public import Papers.arxiv_2609_28118.Defs

import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FinCases

/-!
# FR-Triple Preservation Under Replacements and Base Claw-Free Cubic Graphs

This module proves that the diamond-replacement and digon-replacement operations preserve the
existence of Fan--Raspaud triples (FR-triples), and exhibits explicit FR-triples for the base
graphs `K₄`, `K₂³`, and every ring of `k ≥ 2` diamonds.

## Main declarations

* `Papers.arxiv_2609_28118.hasFRTriple_diamondReplace`: diamond replacement preserves the
  existence of an FR-triple on any loopless multigraph.
* `Papers.arxiv_2609_28118.hasFRTriple_digonReplace`: digon replacement preserves the existence
  of an FR-triple on any loopless multigraph.
* `Papers.arxiv_2609_28118.hasFRTriple_k4Graph`: the complete graph `K₄` admits an FR-triple.
* `Papers.arxiv_2609_28118.hasFRTriple_k2ThreeGraph`: the triple-edge graph `K₂³` admits an
  FR-triple.
* `Papers.arxiv_2609_28118.hasFRTriple_ringOfDiamonds`: every ring of `k ≥ 2` diamonds admits
  an FR-triple.

## Source correspondence

* `hasFRTriple_diamondReplace`: Lemma `\label{lem:diamond}` (`Manuscript.tex:291-350`) of
  `arXiv:2609.28118`.
* `hasFRTriple_digonReplace`: Lemma `\label{lem:digon-replacement}` (`Manuscript.tex:472-478`) of
  `arXiv:2609.28118`.
* `hasFRTriple_k4Graph`, `hasFRTriple_ringOfDiamonds`: `Manuscript.tex:424` of `arXiv:2609.28118`.
* `hasFRTriple_k2ThreeGraph`: `Manuscript.tex:502` of `arXiv:2609.28118`.

## Formalization Notes

None.
-/

public section

open Set Function
open scoped Graph Sym2

universe u v

namespace Papers.arxiv_2609_28118

/-! ### Generic Edge-Replacement Lifting for FR-Triples -/

section ReplacementBridge

variable {α : Type u} {β : Type v} {δ ε : Type}

private def replaceExtend {G : Graph α β} (H : Graph (α ⊕ δ) (β ⊕ ε)) (e₀ : β)
    (M : Set E(G)) (S : Set ε) : Set E(H) :=
  { e | (∃ e' : E(G), e' ∈ M ∧ e'.1 ≠ e₀ ∧ e.1 = Sum.inl e'.1) ∨
        (∃ de ∈ S, e.1 = Sum.inr de) }

private theorem replaceExtend_inter_empty {G : Graph α β} {H : Graph (α ⊕ δ) (β ⊕ ε)} {e₀ : β}
    {M₁ M₂ M₃ : Set E(G)} (hinter : M₁ ∩ M₂ ∩ M₃ = ∅)
    {S₁ S₂ S₃ : Set ε} (hS : S₁ ∩ S₂ ∩ S₃ = ∅) :
    replaceExtend H e₀ M₁ S₁ ∩ replaceExtend H e₀ M₂ S₂ ∩ replaceExtend H e₀ M₃ S₃ = ∅ := by
  ext e
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨h1, h2⟩, h3⟩
  rcases h1 with ⟨e₁, he₁, _, h1eq⟩ | ⟨d₁, hd₁, h1eq⟩
  · rcases h2 with ⟨e₂, he₂, _, h2eq⟩ | ⟨_, _, h2eq⟩
    · rcases h3 with ⟨e₃, he₃, _, h3eq⟩ | ⟨_, _, h3eq⟩
      · have h12 : e₁ = e₂ := Subtype.ext (Sum.inl.inj (h1eq.symm.trans h2eq))
        have h13 : e₁ = e₃ := Subtype.ext (Sum.inl.inj (h1eq.symm.trans h3eq))
        subst h12; subst h13
        have hmem : e₁ ∈ M₁ ∩ M₂ ∩ M₃ := ⟨⟨he₁, he₂⟩, he₃⟩
        rw [hinter] at hmem
        exact hmem
      · exact Sum.inl_ne_inr (h1eq.symm.trans h3eq)
    · exact Sum.inl_ne_inr (h1eq.symm.trans h2eq)
  · rcases h2 with ⟨_, _, _, h2eq⟩ | ⟨d₂, hd₂, h2eq⟩
    · exact Sum.inr_ne_inl (h1eq.symm.trans h2eq)
    · rcases h3 with ⟨_, _, _, h3eq⟩ | ⟨d₃, hd₃, h3eq⟩
      · exact Sum.inr_ne_inl (h1eq.symm.trans h3eq)
      · have h12 : d₁ = d₂ := Sum.inr.inj (h1eq.symm.trans h2eq)
        have h13 : d₁ = d₃ := Sum.inr.inj (h1eq.symm.trans h3eq)
        subst h12; subst h13
        have hmem : d₁ ∈ S₁ ∩ S₂ ∩ S₃ := ⟨⟨hd₁, hd₂⟩, hd₃⟩
        rw [hS] at hmem
        exact hmem

private theorem replaceExtend_isPerfectMatching_of_mem {G : Graph α β}
    {H : Graph (α ⊕ δ) (β ⊕ ε)} [H.Loopless] {e₀ : β} {u v : α} (huv : G.IsLink e₀ u v)
    (hV : V(H) = Sum.inl '' V(G) ∪ Sum.inr '' Set.univ)
    (hE : E(H) = Sum.inl '' (E(G) \ {e₀}) ∪ Sum.inr '' Set.univ)
    (hinc_inl : ∀ e x, H.Inc (Sum.inl e) x ↔ ∃ a : α, x = Sum.inl a ∧ e ≠ e₀ ∧ G.Inc e a)
    {M : Set E(G)} (hM : G.IsPerfectMatching M) (he₀ : ⟨e₀, huv.edge_mem⟩ ∈ M)
    {S : Set ε}
    (hdisj : ∀ d₁ ∈ S, ∀ d₂ ∈ S, d₁ ≠ d₂ → ∀ x, ¬ (H.Inc (Sum.inr d₁) x ∧ H.Inc (Sum.inr d₂) x))
    (hinl : ∀ d ∈ S, ∀ a : α, H.Inc (Sum.inr d) (Sum.inl a) → a = u ∨ a = v)
    (hcov_u : ∃ d ∈ S, H.Inc (Sum.inr d) (Sum.inl u))
    (hcov_v : ∃ d ∈ S, H.Inc (Sum.inr d) (Sum.inl v))
    (hcov_inr : ∀ y : δ, ∃ d ∈ S, H.Inc (Sum.inr d) (Sum.inr y)) :
    H.IsPerfectMatching (replaceExtend H e₀ M S) := by
  have hmem_inr : ∀ d : ε, Sum.inr d ∈ E(H) := fun d ↦ by
    rw [hE]; exact .inr ⟨d, trivial, rfl⟩
  have hdisj_cross : ∀ {e₁ : E(G)}, e₁ ∈ M → e₁.1 ≠ e₀ → ∀ {a : α}, G.Inc e₁.1 a →
      ∀ {d : ε}, d ∈ S → ¬ H.Inc (Sum.inr d) (Sum.inl a) := by
    intro e₁ he₁ he₁ne a hinc₁ d hd hincd
    rcases hinl d hd a hincd with rfl | rfl
    · have h10 := (Graph.isPerfectMatching_def.mp hM).1.eq_of_inc he₁ he₀ hinc₁ huv.inc_left
      exact he₁ne (congrArg Subtype.val h10)
    · have h10 := (Graph.isPerfectMatching_def.mp hM).1.eq_of_inc he₁ he₀ hinc₁ huv.inc_right
      exact he₁ne (congrArg Subtype.val h10)
  rw [Graph.isPerfectMatching_def, Graph.isMatching_def]
  refine ⟨⟨fun e _ x hl ↦ H.not_isLoopAt e.1 x hl, ?_⟩, ?_⟩
  · intro e he f hf hne x ⟨hxe, hxf⟩
    rcases he with ⟨e₁, he₁, he₁ne, heeq⟩ | ⟨d₁, hd₁, heeq⟩
    · rw [heeq, hinc_inl] at hxe
      rcases hxe with ⟨a, rfl, _, hinc₁⟩
      rcases hf with ⟨e₂, he₂, _, hfeq⟩ | ⟨d₂, hd₂, hfeq⟩
      · rw [hfeq, hinc_inl] at hxf
        rcases hxf with ⟨a', ha', _, hinc₂⟩
        cases ha'
        have h12 := (Graph.isPerfectMatching_def.mp hM).1.eq_of_inc he₁ he₂ hinc₁ hinc₂
        exact hne (Subtype.ext (heeq.trans (hfeq.trans (congrArg (fun z : E(G) ↦ Sum.inl z.1)
          h12.symm)).symm))
      · rw [hfeq] at hxf
        exact hdisj_cross he₁ he₁ne hinc₁ hd₂ hxf
    · rw [heeq] at hxe
      rcases hf with ⟨e₂, he₂, he₂ne, hfeq⟩ | ⟨d₂, hd₂, hfeq⟩
      · rw [hfeq, hinc_inl] at hxf
        rcases hxf with ⟨a, rfl, _, hinc₂⟩
        exact hdisj_cross he₂ he₂ne hinc₂ hd₁ hxe
      · rw [hfeq] at hxf
        have hdne : d₁ ≠ d₂ := fun h ↦ hne (Subtype.ext (heeq.trans (h ▸ hfeq.symm)))
        exact hdisj d₁ hd₁ d₂ hd₂ hdne x ⟨hxe, hxf⟩
  · intro ⟨x, hx⟩
    rw [hV] at hx
    rcases hx with ⟨a, ha, rfl⟩ | ⟨y, _, rfl⟩
    · by_cases hau : a = u
      · subst hau
        obtain ⟨d, hd, hinc⟩ := hcov_u
        exact ⟨⟨Sum.inr d, hmem_inr d⟩, .inr ⟨d, hd, rfl⟩, hinc⟩
      · by_cases hav : a = v
        · subst hav
          obtain ⟨d, hd, hinc⟩ := hcov_v
          exact ⟨⟨Sum.inr d, hmem_inr d⟩, .inr ⟨d, hd, rfl⟩, hinc⟩
        · obtain ⟨e', he'M, he'inc⟩ := (Graph.isPerfectMatching_def.mp hM).2 ⟨a, ha⟩
          have hne : e'.1 ≠ e₀ := by
            intro heq
            rw [heq] at he'inc
            rcases he'inc.eq_or_eq_of_isLink huv with rfl | rfl
            · exact hau rfl
            · exact hav rfl
          have he'mem : Sum.inl e'.1 ∈ E(H) := by
            rw [hE]; exact .inl ⟨e'.1, ⟨e'.2, hne⟩, rfl⟩
          exact ⟨⟨Sum.inl e'.1, he'mem⟩, .inl ⟨e', he'M, hne, rfl⟩,
            (hinc_inl e'.1 (Sum.inl a)).mpr ⟨a, rfl, hne, he'inc⟩⟩
    · obtain ⟨d, hd, hinc⟩ := hcov_inr y
      exact ⟨⟨Sum.inr d, hmem_inr d⟩, .inr ⟨d, hd, rfl⟩, hinc⟩

private theorem replaceExtend_isPerfectMatching_of_notMem {G : Graph α β}
    {H : Graph (α ⊕ δ) (β ⊕ ε)} [H.Loopless] {e₀ : β} {u v : α} (huv : G.IsLink e₀ u v)
    (hV : V(H) = Sum.inl '' V(G) ∪ Sum.inr '' Set.univ)
    (hE : E(H) = Sum.inl '' (E(G) \ {e₀}) ∪ Sum.inr '' Set.univ)
    (hinc_inl : ∀ e x, H.Inc (Sum.inl e) x ↔ ∃ a : α, x = Sum.inl a ∧ e ≠ e₀ ∧ G.Inc e a)
    {M : Set E(G)} (hM : G.IsPerfectMatching M) (he₀ : ⟨e₀, huv.edge_mem⟩ ∉ M)
    {S : Set ε}
    (hdisj : ∀ d₁ ∈ S, ∀ d₂ ∈ S, d₁ ≠ d₂ → ∀ x, ¬ (H.Inc (Sum.inr d₁) x ∧ H.Inc (Sum.inr d₂) x))
    (hinl : ∀ d ∈ S, ∀ a : α, ¬ H.Inc (Sum.inr d) (Sum.inl a))
    (hcov_inr : ∀ y : δ, ∃ d ∈ S, H.Inc (Sum.inr d) (Sum.inr y)) :
    H.IsPerfectMatching (replaceExtend H e₀ M S) := by
  have hmem_inr : ∀ d : ε, Sum.inr d ∈ E(H) := fun d ↦ by
    rw [hE]; exact .inr ⟨d, trivial, rfl⟩
  rw [Graph.isPerfectMatching_def, Graph.isMatching_def]
  refine ⟨⟨fun e _ x hl ↦ H.not_isLoopAt e.1 x hl, ?_⟩, ?_⟩
  · intro e he f hf hne x ⟨hxe, hxf⟩
    rcases he with ⟨e₁, he₁, _, heeq⟩ | ⟨d₁, hd₁, heeq⟩
    · rw [heeq, hinc_inl] at hxe
      rcases hxe with ⟨a, rfl, _, hinc₁⟩
      rcases hf with ⟨e₂, he₂, _, hfeq⟩ | ⟨d₂, hd₂, hfeq⟩
      · rw [hfeq, hinc_inl] at hxf
        rcases hxf with ⟨a', ha', _, hinc₂⟩
        cases ha'
        have h12 := (Graph.isPerfectMatching_def.mp hM).1.eq_of_inc he₁ he₂ hinc₁ hinc₂
        exact hne (Subtype.ext (heeq.trans (hfeq.trans (congrArg (fun z : E(G) ↦ Sum.inl z.1)
          h12.symm)).symm))
      · rw [hfeq] at hxf
        exact hinl d₂ hd₂ a hxf
    · rw [heeq] at hxe
      rcases hf with ⟨_, _, _, hfeq⟩ | ⟨d₂, hd₂, hfeq⟩
      · rw [hfeq, hinc_inl] at hxf
        rcases hxf with ⟨a, rfl, _, _⟩
        exact hinl d₁ hd₁ a hxe
      · rw [hfeq] at hxf
        have hdne : d₁ ≠ d₂ := fun h ↦ hne (Subtype.ext (heeq.trans (h ▸ hfeq.symm)))
        exact hdisj d₁ hd₁ d₂ hd₂ hdne x ⟨hxe, hxf⟩
  · intro ⟨x, hx⟩
    rw [hV] at hx
    rcases hx with ⟨a, ha, rfl⟩ | ⟨y, _, rfl⟩
    · obtain ⟨e', he'M, he'inc⟩ := (Graph.isPerfectMatching_def.mp hM).2 ⟨a, ha⟩
      have hne : e'.1 ≠ e₀ := fun heq ↦ he₀ (by convert he'M using 1; exact Subtype.ext heq.symm)
      have he'mem : Sum.inl e'.1 ∈ E(H) := by
        rw [hE]; exact .inl ⟨e'.1, ⟨e'.2, hne⟩, rfl⟩
      exact ⟨⟨Sum.inl e'.1, he'mem⟩, .inl ⟨e', he'M, hne, rfl⟩,
        (hinc_inl e'.1 (Sum.inl a)).mpr ⟨a, rfl, hne, he'inc⟩⟩
    · obtain ⟨d, hd, hinc⟩ := hcov_inr y
      exact ⟨⟨Sum.inr d, hmem_inr d⟩, .inr ⟨d, hd, rfl⟩, hinc⟩

private theorem hasFRTriple_of_replaceExtend {G : Graph α β}
    {H : Graph (α ⊕ δ) (β ⊕ ε)} [H.Loopless] {e₀ : β} {u v : α} (huv : G.IsLink e₀ u v)
    (hV : V(H) = Sum.inl '' V(G) ∪ Sum.inr '' Set.univ)
    (hE : E(H) = Sum.inl '' (E(G) \ {e₀}) ∪ Sum.inr '' Set.univ)
    (hinc_inl : ∀ e x, H.Inc (Sum.inl e) x ↔ ∃ a : α, x = Sum.inl a ∧ e ≠ e₀ ∧ G.Inc e a)
    {SP SA SB : Set ε} (hPA : SP ∩ SA = ∅) (hAB : SA ∩ SB = ∅)
    (hP_disj : ∀ d₁ ∈ SP, ∀ d₂ ∈ SP, d₁ ≠ d₂ → ∀ x, ¬ (H.Inc (Sum.inr d₁) x ∧ H.Inc (Sum.inr d₂) x))
    (hP_inl : ∀ d ∈ SP, ∀ a : α, H.Inc (Sum.inr d) (Sum.inl a) → a = u ∨ a = v)
    (hP_cov_u : ∃ d ∈ SP, H.Inc (Sum.inr d) (Sum.inl u))
    (hP_cov_v : ∃ d ∈ SP, H.Inc (Sum.inr d) (Sum.inl v))
    (hP_cov_inr : ∀ y : δ, ∃ d ∈ SP, H.Inc (Sum.inr d) (Sum.inr y))
    (hA_disj : ∀ d₁ ∈ SA, ∀ d₂ ∈ SA, d₁ ≠ d₂ → ∀ x, ¬ (H.Inc (Sum.inr d₁) x ∧ H.Inc (Sum.inr d₂) x))
    (hA_inl : ∀ d ∈ SA, ∀ a : α, ¬ H.Inc (Sum.inr d) (Sum.inl a))
    (hA_cov_inr : ∀ y : δ, ∃ d ∈ SA, H.Inc (Sum.inr d) (Sum.inr y))
    (hB_disj : ∀ d₁ ∈ SB, ∀ d₂ ∈ SB, d₁ ≠ d₂ → ∀ x, ¬ (H.Inc (Sum.inr d₁) x ∧ H.Inc (Sum.inr d₂) x))
    (hB_inl : ∀ d ∈ SB, ∀ a : α, ¬ H.Inc (Sum.inr d) (Sum.inl a))
    (hB_cov_inr : ∀ y : δ, ∃ d ∈ SB, H.Inc (Sum.inr d) (Sum.inr y))
    (hFR : HasFRTriple G) : HasFRTriple H := by
  classical
  rw [hasFRTriple_def] at hFR ⊢
  rcases hFR with ⟨M₁, M₂, M₃, hFR⟩
  rw [isFRTriple_def] at hFR
  rcases hFR with ⟨hM₁, hM₂, hM₃, hinter⟩
  let e₀' : E(G) := ⟨e₀, huv.edge_mem⟩
  by_cases hsome : e₀' ∈ M₁ ∨ e₀' ∈ M₂ ∨ e₀' ∈ M₃
  · let pick : Set E(G) → Set ε := fun M ↦ if e₀' ∈ M then SP else SA
    have hpm : ∀ {M : Set E(G)}, G.IsPerfectMatching M →
        H.IsPerfectMatching (replaceExtend H e₀ M (pick M)) := by
      intro M hM
      simp only [pick]
      split_ifs with h
      · exact replaceExtend_isPerfectMatching_of_mem huv hV hE hinc_inl hM h
          hP_disj hP_inl hP_cov_u hP_cov_v hP_cov_inr
      · exact replaceExtend_isPerfectMatching_of_notMem huv hV hE hinc_inl hM h
          hA_disj hA_inl hA_cov_inr
    refine ⟨replaceExtend H e₀ M₁ (pick M₁), replaceExtend H e₀ M₂ (pick M₂),
      replaceExtend H e₀ M₃ (pick M₃), ?_⟩
    rw [isFRTriple_def]
    refine ⟨hpm hM₁, hpm hM₂, hpm hM₃, replaceExtend_inter_empty hinter ?_⟩
    ext d
    simp only [pick, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hd1, hd2⟩, hd3⟩
    have hnotall : e₀' ∉ M₁ ∨ e₀' ∉ M₂ ∨ e₀' ∉ M₃ := by
      by_contra h
      push Not at h
      have hm : e₀' ∈ M₁ ∩ M₂ ∩ M₃ := ⟨⟨h.1, h.2.1⟩, h.2.2⟩
      rw [hinter] at hm
      exact hm
    have hdP : d ∈ SP := by
      rcases hsome with h | h | h
      · simpa [h] using hd1
      · simpa [h] using hd2
      · simpa [h] using hd3
    have hdA : d ∈ SA := by
      rcases hnotall with h | h | h
      · simpa [h] using hd1
      · simpa [h] using hd2
      · simpa [h] using hd3
    have hmem : d ∈ SP ∩ SA := ⟨hdP, hdA⟩
    rw [hPA] at hmem
    exact hmem
  · push Not at hsome
    rcases hsome with ⟨h1, h2, h3⟩
    refine ⟨replaceExtend H e₀ M₁ SA, replaceExtend H e₀ M₂ SA, replaceExtend H e₀ M₃ SB, ?_⟩
    rw [isFRTriple_def]
    refine ⟨replaceExtend_isPerfectMatching_of_notMem huv hV hE hinc_inl hM₁ h1
        hA_disj hA_inl hA_cov_inr,
      replaceExtend_isPerfectMatching_of_notMem huv hV hE hinc_inl hM₂ h2
        hA_disj hA_inl hA_cov_inr,
      replaceExtend_isPerfectMatching_of_notMem huv hV hE hinc_inl hM₃ h3
        hB_disj hB_inl hB_cov_inr,
      replaceExtend_inter_empty hinter ?_⟩
    rw [Set.inter_self, hAB]

end ReplacementBridge

/-! ### Diamond and Digon Replacement Preserve FR-Triples -/

section Replacements

variable {α : Type u} {β : Type v}

private theorem diamondReplace_inc_inl_iff {G : Graph α β} {e₀ : β} {u v : α}
    (huv : G.IsLink e₀ u v) (e : β) (x : α ⊕ DiamondVert) :
    (diamondReplace G huv).Inc (Sum.inl e) x ↔
      ∃ a : α, x = Sum.inl a ∧ e ≠ e₀ ∧ G.Inc e a := by
  constructor
  · rintro ⟨y, hy⟩
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        rw [diamondReplace_isLink_inl_inl_inl] at hy
        exact ⟨a, rfl, hy.1, b, hy.2⟩
      | inr d => exact absurd hy (diamondReplace_not_isLink_inl_inr_right G huv e _ d)
    | inr d => exact absurd hy (diamondReplace_not_isLink_inl_inr_left G huv e d y)
  · rintro ⟨a, rfl, hne, b, hab⟩
    exact ⟨Sum.inl b, (diamondReplace_isLink_inl_inl_inl G huv e a b).mpr ⟨hne, hab⟩⟩

private theorem diamondReplace_inc_inr_iff {G : Graph α β} {e₀ : β} {u v : α}
    (huv : G.IsLink e₀ u v) (de : DiamondEdge) (x : α ⊕ DiamondVert) :
    (diamondReplace G huv).Inc (Sum.inr de) x ↔
      match de with
      | .ux => x = Sum.inl u ∨ x = Sum.inr .head
      | .xp => x = Sum.inr .head ∨ x = Sum.inr .midP
      | .xq => x = Sum.inr .head ∨ x = Sum.inr .midQ
      | .pq => x = Sum.inr .midP ∨ x = Sum.inr .midQ
      | .yp => x = Sum.inr .tail ∨ x = Sum.inr .midP
      | .yq => x = Sum.inr .tail ∨ x = Sum.inr .midQ
      | .yv => x = Sum.inr .tail ∨ x = Sum.inl v := by
  cases de <;> (
    simp only [Graph.Inc, diamondReplace_isLink_inr]
    constructor
    · rintro ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> simp
    · rintro (rfl | rfl) <;> simp)

/-- Diamond replacement preserves the existence of an FR-triple on any loopless multigraph. -/
theorem hasFRTriple_diamondReplace {G : Graph α β} [G.Loopless] {e₀ : β} {u v : α}
    (huv : G.IsLink e₀ u v) (hFR : HasFRTriple G) : HasFRTriple (diamondReplace G huv) := by
  have huv_ne : u ≠ v := fun h ↦ G.not_isLoopAt e₀ u (h ▸ huv)
  refine hasFRTriple_of_replaceExtend huv
    (vertexSet_diamondReplace G huv) (edgeSet_diamondReplace G huv)
    (diamondReplace_inc_inl_iff huv)
    (SP := ({.ux, .pq, .yv} : Set DiamondEdge))
    (SA := ({.xp, .yq} : Set DiamondEdge))
    (SB := ({.xq, .yp} : Set DiamondEdge))
    (by ext d; cases d <;> simp) (by ext d; cases d <;> simp)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hFR
  · intro d₁ hd₁ d₂ hd₂ hne x ⟨h1, h2⟩
    rw [diamondReplace_inc_inr_iff] at h1 h2
    rcases hd₁ with rfl | rfl | rfl <;> rcases hd₂ with rfl | rfl | rfl
    · exact hne rfl
    · rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> cases h
    · rcases h1 with rfl | rfl <;> rcases h2 with h | h
      · cases h
      · exact huv_ne (Sum.inl.inj h)
      · cases h
      · cases h
    · rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> cases h
    · exact hne rfl
    · rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> cases h
    · rcases h1 with rfl | rfl <;> rcases h2 with h | h
      · cases h
      · cases h
      · exact huv_ne (Sum.inl.inj h).symm
      · cases h
    · rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> cases h
    · exact hne rfl
  · intro d hd a hinc
    rw [diamondReplace_inc_inr_iff] at hinc
    rcases hd with rfl | rfl | rfl
    · rcases hinc with h | h
      · exact .inl (Sum.inl.inj h)
      · cases h
    · rcases hinc with h | h <;> cases h
    · rcases hinc with h | h
      · cases h
      · exact .inr (Sum.inl.inj h)
  · exact ⟨.ux, by simp, (diamondReplace_inc_inr_iff huv .ux _).mpr (.inl rfl)⟩
  · exact ⟨.yv, by simp, (diamondReplace_inc_inr_iff huv .yv _).mpr (.inr rfl)⟩
  · intro y
    cases y with
    | head => exact ⟨.ux, by simp, (diamondReplace_inc_inr_iff huv .ux _).mpr (.inr rfl)⟩
    | midP => exact ⟨.pq, by simp, (diamondReplace_inc_inr_iff huv .pq _).mpr (.inl rfl)⟩
    | midQ => exact ⟨.pq, by simp, (diamondReplace_inc_inr_iff huv .pq _).mpr (.inr rfl)⟩
    | tail => exact ⟨.yv, by simp, (diamondReplace_inc_inr_iff huv .yv _).mpr (.inl rfl)⟩
  · intro d₁ hd₁ d₂ hd₂ hne x ⟨h1, h2⟩
    rw [diamondReplace_inc_inr_iff] at h1 h2
    rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl
    · exact hne rfl
    · rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> cases h
    · rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> cases h
    · exact hne rfl
  · intro d hd a hinc
    rw [diamondReplace_inc_inr_iff] at hinc
    rcases hd with rfl | rfl <;> rcases hinc with h | h <;> cases h
  · intro y
    cases y with
    | head => exact ⟨.xp, by simp, (diamondReplace_inc_inr_iff huv .xp _).mpr (.inl rfl)⟩
    | midP => exact ⟨.xp, by simp, (diamondReplace_inc_inr_iff huv .xp _).mpr (.inr rfl)⟩
    | midQ => exact ⟨.yq, by simp, (diamondReplace_inc_inr_iff huv .yq _).mpr (.inr rfl)⟩
    | tail => exact ⟨.yq, by simp, (diamondReplace_inc_inr_iff huv .yq _).mpr (.inl rfl)⟩
  · intro d₁ hd₁ d₂ hd₂ hne x ⟨h1, h2⟩
    rw [diamondReplace_inc_inr_iff] at h1 h2
    rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl
    · exact hne rfl
    · rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> cases h
    · rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> cases h
    · exact hne rfl
  · intro d hd a hinc
    rw [diamondReplace_inc_inr_iff] at hinc
    rcases hd with rfl | rfl <;> rcases hinc with h | h <;> cases h
  · intro y
    cases y with
    | head => exact ⟨.xq, by simp, (diamondReplace_inc_inr_iff huv .xq _).mpr (.inl rfl)⟩
    | midP => exact ⟨.yp, by simp, (diamondReplace_inc_inr_iff huv .yp _).mpr (.inr rfl)⟩
    | midQ => exact ⟨.xq, by simp, (diamondReplace_inc_inr_iff huv .xq _).mpr (.inr rfl)⟩
    | tail => exact ⟨.yp, by simp, (diamondReplace_inc_inr_iff huv .yp _).mpr (.inl rfl)⟩

private theorem digonReplace_inc_inl_iff {G : Graph α β} {e₀ : β} {u v : α}
    (huv : G.IsLink e₀ u v) (e : β) (x : α ⊕ DigonVert) :
    (digonReplace G huv).Inc (Sum.inl e) x ↔
      ∃ a : α, x = Sum.inl a ∧ e ≠ e₀ ∧ G.Inc e a := by
  constructor
  · rintro ⟨y, hy⟩
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        rw [digonReplace_isLink_inl_inl_inl] at hy
        exact ⟨a, rfl, hy.1, b, hy.2⟩
      | inr d => exact absurd hy (digonReplace_not_isLink_inl_inr_right G huv e _ d)
    | inr d => exact absurd hy (digonReplace_not_isLink_inl_inr_left G huv e d y)
  · rintro ⟨a, rfl, hne, b, hab⟩
    exact ⟨Sum.inl b, (digonReplace_isLink_inl_inl_inl G huv e a b).mpr ⟨hne, hab⟩⟩

private theorem digonReplace_inc_inr_iff {G : Graph α β} {e₀ : β} {u v : α}
    (huv : G.IsLink e₀ u v) (de : DigonEdge) (x : α ⊕ DigonVert) :
    (digonReplace G huv).Inc (Sum.inr de) x ↔
      match de with
      | .ux => x = Sum.inl u ∨ x = Sum.inr .head
      | .e1 => x = Sum.inr .head ∨ x = Sum.inr .tail
      | .e2 => x = Sum.inr .head ∨ x = Sum.inr .tail
      | .yv => x = Sum.inr .tail ∨ x = Sum.inl v := by
  cases de <;> (
    simp only [Graph.Inc, digonReplace_isLink_inr]
    constructor
    · rintro ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> simp
    · rintro (rfl | rfl) <;> simp)

/-- Digon replacement preserves the existence of an FR-triple on any loopless multigraph. -/
theorem hasFRTriple_digonReplace {G : Graph α β} [G.Loopless] {e₀ : β} {u v : α}
    (huv : G.IsLink e₀ u v) (hFR : HasFRTriple G) : HasFRTriple (digonReplace G huv) := by
  have huv_ne : u ≠ v := fun h ↦ G.not_isLoopAt e₀ u (h ▸ huv)
  refine hasFRTriple_of_replaceExtend huv
    (vertexSet_digonReplace G huv) (edgeSet_digonReplace G huv)
    (digonReplace_inc_inl_iff huv)
    (SP := ({.ux, .yv} : Set DigonEdge))
    (SA := ({.e1} : Set DigonEdge))
    (SB := ({.e2} : Set DigonEdge))
    (by ext d; cases d <;> simp) (by ext d; cases d <;> simp)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hFR
  · intro d₁ hd₁ d₂ hd₂ hne x ⟨h1, h2⟩
    rw [digonReplace_inc_inr_iff] at h1 h2
    rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl
    · exact hne rfl
    · rcases h1 with rfl | rfl <;> rcases h2 with h | h
      · cases h
      · exact huv_ne (Sum.inl.inj h)
      · cases h
      · cases h
    · rcases h1 with rfl | rfl <;> rcases h2 with h | h
      · cases h
      · cases h
      · exact huv_ne (Sum.inl.inj h).symm
      · cases h
    · exact hne rfl
  · intro d hd a hinc
    rw [digonReplace_inc_inr_iff] at hinc
    rcases hd with rfl | rfl
    · rcases hinc with h | h
      · exact .inl (Sum.inl.inj h)
      · cases h
    · rcases hinc with h | h
      · cases h
      · exact .inr (Sum.inl.inj h)
  · exact ⟨.ux, by simp, (digonReplace_inc_inr_iff huv .ux _).mpr (.inl rfl)⟩
  · exact ⟨.yv, by simp, (digonReplace_inc_inr_iff huv .yv _).mpr (.inr rfl)⟩
  · intro y
    cases y with
    | head => exact ⟨.ux, by simp, (digonReplace_inc_inr_iff huv .ux _).mpr (.inr rfl)⟩
    | tail => exact ⟨.yv, by simp, (digonReplace_inc_inr_iff huv .yv _).mpr (.inl rfl)⟩
  · intro d₁ hd₁ d₂ hd₂ hne _ _
    rw [Set.mem_singleton_iff] at hd₁ hd₂
    exact hne (hd₁.trans hd₂.symm)
  · intro d hd a hinc
    rw [Set.mem_singleton_iff] at hd; subst hd
    rw [digonReplace_inc_inr_iff] at hinc
    rcases hinc with h | h <;> cases h
  · intro y
    exact ⟨.e1, Set.mem_singleton _,
      (digonReplace_inc_inr_iff huv .e1 _).mpr (by cases y <;> simp)⟩
  · intro d₁ hd₁ d₂ hd₂ hne _ _
    rw [Set.mem_singleton_iff] at hd₁ hd₂
    exact hne (hd₁.trans hd₂.symm)
  · intro d hd a hinc
    rw [Set.mem_singleton_iff] at hd; subst hd
    rw [digonReplace_inc_inr_iff] at hinc
    rcases hinc with h | h <;> cases h
  · intro y
    exact ⟨.e2, Set.mem_singleton _,
      (digonReplace_inc_inr_iff huv .e2 _).mpr (by cases y <;> simp)⟩

end Replacements

/-! ### Base Graphs `K₄`, `K₂³`, and Rings of Diamonds -/

section BaseGraphs

private theorem isPerfectMatching_k4_pair (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d) :
    k4Graph.IsPerfectMatching {e : E(k4Graph) | e.1 = s(a, b) ∨ e.1 = s(c, d)} := by
  rw [k4Graph_def, Graph.isPerfectMatching_def, Graph.isMatching_def]
  refine ⟨⟨fun e _ x hl ↦ (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).not_isLoopAt e.1 x hl,
    ?_⟩, ?_⟩
  · intro e he f hf hne x ⟨hxe, hxf⟩
    have hx_e : x ∈ e.1 := ((Graph.inc_ofSimpleGraph (H := (⊤ : SimpleGraph (Fin 4)))).mp hxe).2
    have hx_f : x ∈ f.1 := ((Graph.inc_ofSimpleGraph (H := (⊤ : SimpleGraph (Fin 4)))).mp hxf).2
    rcases he with he | he <;> rcases hf with hf | hf
    · exact hne (Subtype.ext (he.trans hf.symm))
    · rw [he, Sym2.mem_iff] at hx_e
      rw [hf, Sym2.mem_iff] at hx_f
      rcases hx_e with rfl | rfl <;> rcases hx_f with h | h
      · exact hac h
      · exact had h
      · exact hbc h
      · exact hbd h
    · rw [he, Sym2.mem_iff] at hx_e
      rw [hf, Sym2.mem_iff] at hx_f
      rcases hx_e with rfl | rfl <;> rcases hx_f with h | h
      · exact hac h.symm
      · exact hbc h.symm
      · exact had h.symm
      · exact hbd h.symm
    · exact hne (Subtype.ext (he.trans hf.symm))
  · intro ⟨x, _⟩
    have hab_mem : s(a, b) ∈ E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) := by
      rw [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet]
      exact hab
    have hcd_mem : s(c, d) ∈ E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) := by
      rw [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet]
      exact hcd
    rcases hcov x with hx | hx | hx | hx <;> rw [hx]
    · refine ⟨⟨s(a, b), hab_mem⟩, .inl rfl, ?_⟩
      exact (Graph.inc_ofSimpleGraph (H := (⊤ : SimpleGraph (Fin 4)))).mpr
        ⟨hab, Sym2.mem_mk_left a b⟩
    · refine ⟨⟨s(a, b), hab_mem⟩, .inl rfl, ?_⟩
      exact (Graph.inc_ofSimpleGraph (H := (⊤ : SimpleGraph (Fin 4)))).mpr
        ⟨hab, Sym2.mem_mk_right a b⟩
    · refine ⟨⟨s(c, d), hcd_mem⟩, .inr rfl, ?_⟩
      exact (Graph.inc_ofSimpleGraph (H := (⊤ : SimpleGraph (Fin 4)))).mpr
        ⟨hcd, Sym2.mem_mk_left c d⟩
    · refine ⟨⟨s(c, d), hcd_mem⟩, .inr rfl, ?_⟩
      exact (Graph.inc_ofSimpleGraph (H := (⊤ : SimpleGraph (Fin 4)))).mpr
        ⟨hcd, Sym2.mem_mk_right c d⟩

/-- The complete graph `K₄` admits an FR-triple formed by its three pairwise disjoint perfect
matchings. -/
theorem hasFRTriple_k4Graph : HasFRTriple k4Graph := by
  rw [hasFRTriple_def]
  let M₁ : Set E(k4Graph) := {e | e.1 = s(0, 1) ∨ e.1 = s(2, 3)}
  let M₂ : Set E(k4Graph) := {e | e.1 = s(0, 2) ∨ e.1 = s(1, 3)}
  let M₃ : Set E(k4Graph) := {e | e.1 = s(0, 3) ∨ e.1 = s(1, 2)}
  refine ⟨M₁, M₂, M₃, ?_⟩
  rw [isFRTriple_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isPerfectMatching_k4_pair 0 1 2 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun x ↦ by fin_cases x <;> simp)
  · exact isPerfectMatching_k4_pair 0 2 1 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun x ↦ by fin_cases x <;> simp)
  · exact isPerfectMatching_k4_pair 0 3 1 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun x ↦ by fin_cases x <;> simp)
  · ext e
    simp only [M₁, M₂, M₃, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨h1, h2⟩, _⟩
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      exact absurd (h1.symm.trans h2) (by decide)

private theorem isPerfectMatching_k2Three_singleton (i : Fin 3) :
    k2ThreeGraph.IsPerfectMatching {e : E(k2ThreeGraph) | e.1 = i} := by
  rw [k2ThreeGraph_def, Graph.isPerfectMatching_def, Graph.isMatching_def]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e _ x hl
    simp [Graph.banana_isLoopAt] at hl
  · intro e he f hf hne _ _
    exact hne (Subtype.ext (he.trans hf.symm))
  · intro ⟨x, _⟩
    have hi : i ∈ E(Graph.banana false true (Set.univ : Set (Fin 3))) :=
      ((Graph.banana_inc (u := false) (v := true) (edgeSet := Set.univ) (e := i) (x := false)).mpr
        ⟨Set.mem_univ i, .inl rfl⟩).edge_mem
    refine ⟨⟨i, hi⟩, rfl, ?_⟩
    rw [Graph.banana_inc]
    refine ⟨Set.mem_univ i, ?_⟩
    cases x <;> simp

/-- The triple-edge multigraph `K₂³` admits an FR-triple formed by its three singleton edge
matchings. -/
theorem hasFRTriple_k2ThreeGraph : HasFRTriple k2ThreeGraph := by
  rw [hasFRTriple_def]
  refine ⟨{e | e.1 = 0}, {e | e.1 = 1}, {e | e.1 = 2}, ?_⟩
  rw [isFRTriple_def]
  refine ⟨isPerfectMatching_k2Three_singleton 0,
    isPerfectMatching_k2Three_singleton 1,
    isPerfectMatching_k2Three_singleton 2, ?_⟩
  ext e
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨h0, h1⟩, _⟩
  exact absurd (h0.symm.trans h1) (by decide)

private theorem ringOfDiamonds_inc_iff (k : ℕ) (hk : 2 ≤ k) (i : Fin k) (re : RingDiamondEdge)
    (x : Fin k × DiamondVert) :
    (ringOfDiamonds k hk).Inc (i, re) x ↔
      match re with
      | .xp => x = (i, .head) ∨ x = (i, .midP)
      | .xq => x = (i, .head) ∨ x = (i, .midQ)
      | .pq => x = (i, .midP) ∨ x = (i, .midQ)
      | .yp => x = (i, .tail) ∨ x = (i, .midP)
      | .yq => x = (i, .tail) ∨ x = (i, .midQ)
      | .link =>
          x = (i, .tail) ∨
            x = (⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩, .head) := by
  cases re <;> (
    simp only [Graph.Inc, ringOfDiamonds_isLink]
    constructor
    · rintro ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> simp
    · rintro (rfl | rfl) <;> simp)

private theorem ringNext_inj {k : ℕ} {i j : Fin k}
    (h : (i.1 + 1) % k = (j.1 + 1) % k) : i = j := by
  ext
  by_cases hi : i.1 + 1 < k <;> by_cases hj : j.1 + 1 < k
  · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h; omega
  · have hj' : j.1 + 1 = k := by omega
    rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at h; omega
  · have hi' : i.1 + 1 = k := by omega
    rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at h; omega
  · omega

private theorem ringPrev_next {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    ((i.1 + k - 1) % k + 1) % k = i.1 := by
  by_cases hi : i.1 = 0
  · rw [hi, Nat.zero_add]
    have h1 : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : k - 1 + 1 = k := by omega
    rw [h2, Nat.mod_self]
  · have h1 : i.1 + k - 1 = (i.1 - 1) + k := by omega
    have hmod : (i.1 - 1) % k = i.1 - 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : i.1 - 1 + 1 = i.1 := by omega
    rw [h1, Nat.add_mod_right, hmod, h2, Nat.mod_eq_of_lt i.2]

private def ringEdgeMem (k : ℕ) (hk : 2 ≤ k) (i : Fin k) (re : RingDiamondEdge) :
    E(ringOfDiamonds k hk) :=
  ⟨(i, re), by rw [edgeSet_ringOfDiamonds]; trivial⟩

private theorem ringOfDiamonds_isPerfectMatching_intra (k : ℕ) (hk : 2 ≤ k) (choice : Bool) :
    (ringOfDiamonds k hk).IsPerfectMatching
      (cond choice {e | e.1.2 = .xp ∨ e.1.2 = .yq} {e | e.1.2 = .xq ∨ e.1.2 = .yp}) := by
  rw [Graph.isPerfectMatching_def, Graph.isMatching_def]
  refine ⟨⟨fun e _ x hl ↦ (ringOfDiamonds k hk).not_isLoopAt e.1 x hl, ?_⟩, ?_⟩
  · rintro ⟨⟨i₁, r₁⟩, _⟩ he ⟨⟨i₂, r₂⟩, _⟩ hf hne x ⟨hxe, hxf⟩
    cases choice <;> (
      rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;>
        rw [ringOfDiamonds_inc_iff] at hxe hxf <;>
        rcases hxe with rfl | rfl <;> rcases hxf with h | h <;> cases h <;>
        exact hne rfl)
  · rintro ⟨⟨i, d⟩, _⟩
    cases choice with
    | true =>
      cases d with
      | head =>
        refine ⟨ringEdgeMem k hk i .xp, by simp [ringEdgeMem], ?_⟩
        rw [ringEdgeMem, ringOfDiamonds_inc_iff]; exact .inl rfl
      | midP =>
        refine ⟨ringEdgeMem k hk i .xp, by simp [ringEdgeMem], ?_⟩
        rw [ringEdgeMem, ringOfDiamonds_inc_iff]; exact .inr rfl
      | midQ =>
        refine ⟨ringEdgeMem k hk i .yq, by simp [ringEdgeMem], ?_⟩
        rw [ringEdgeMem, ringOfDiamonds_inc_iff]; exact .inr rfl
      | tail =>
        refine ⟨ringEdgeMem k hk i .yq, by simp [ringEdgeMem], ?_⟩
        rw [ringEdgeMem, ringOfDiamonds_inc_iff]; exact .inl rfl
    | false =>
      cases d with
      | head =>
        refine ⟨ringEdgeMem k hk i .xq, by simp [ringEdgeMem], ?_⟩
        rw [ringEdgeMem, ringOfDiamonds_inc_iff]; exact .inl rfl
      | midP =>
        refine ⟨ringEdgeMem k hk i .yp, by simp [ringEdgeMem], ?_⟩
        rw [ringEdgeMem, ringOfDiamonds_inc_iff]; exact .inr rfl
      | midQ =>
        refine ⟨ringEdgeMem k hk i .xq, by simp [ringEdgeMem], ?_⟩
        rw [ringEdgeMem, ringOfDiamonds_inc_iff]; exact .inr rfl
      | tail =>
        refine ⟨ringEdgeMem k hk i .yp, by simp [ringEdgeMem], ?_⟩
        rw [ringEdgeMem, ringOfDiamonds_inc_iff]; exact .inl rfl

/-- Every ring of `k ≥ 2` diamonds admits an FR-triple formed by three pairwise disjoint perfect
matchings. -/
theorem hasFRTriple_ringOfDiamonds (k : ℕ) (hk : 2 ≤ k) :
    HasFRTriple (ringOfDiamonds k hk) := by
  rw [hasFRTriple_def]
  let M₁ : Set E(ringOfDiamonds k hk) := {e | e.1.2 = .pq ∨ e.1.2 = .link}
  let M₂ : Set E(ringOfDiamonds k hk) := {e | e.1.2 = .xp ∨ e.1.2 = .yq}
  let M₃ : Set E(ringOfDiamonds k hk) := {e | e.1.2 = .xq ∨ e.1.2 = .yp}
  refine ⟨M₁, M₂, M₃, ?_⟩
  rw [isFRTriple_def]
  refine ⟨?_, ringOfDiamonds_isPerfectMatching_intra k hk true,
    ringOfDiamonds_isPerfectMatching_intra k hk false, ?_⟩
  · rw [Graph.isPerfectMatching_def, Graph.isMatching_def]
    refine ⟨⟨fun e _ x hl ↦ (ringOfDiamonds k hk).not_isLoopAt e.1 x hl, ?_⟩, ?_⟩
    · rintro ⟨⟨i₁, r₁⟩, _⟩ he ⟨⟨i₂, r₂⟩, _⟩ hf hne x ⟨hxe, hxf⟩
      rcases he with rfl | rfl <;> rcases hf with rfl | rfl
      · rw [ringOfDiamonds_inc_iff] at hxe hxf
        rcases hxe with rfl | rfl <;> rcases hxf with h | h <;> cases h <;> exact hne rfl
      · rw [ringOfDiamonds_inc_iff] at hxe hxf
        rcases hxe with rfl | rfl <;> rcases hxf with h | h <;> cases h
      · rw [ringOfDiamonds_inc_iff] at hxe hxf
        rcases hxe with rfl | rfl <;> rcases hxf with h | h <;> cases h
      · rw [ringOfDiamonds_inc_iff] at hxe hxf
        rcases hxe with rfl | rfl <;> rcases hxf with h | h
        · cases h; exact hne rfl
        · cases h
        · cases h
        · have hij : i₁ = i₂ := ringNext_inj (congrArg (fun z : Fin k × DiamondVert ↦ z.1.1) h)
          subst hij; exact hne rfl
    · rintro ⟨⟨i, d⟩, _⟩
      cases d with
      | head =>
        let p : Fin k := ⟨(i.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩
        refine ⟨ringEdgeMem k hk p .link, .inr rfl, ?_⟩
        rw [ringEdgeMem, ringOfDiamonds_inc_iff]
        right
        exact Prod.ext (Fin.ext (ringPrev_next hk i).symm) rfl
      | midP =>
        refine ⟨ringEdgeMem k hk i .pq, .inl rfl, ?_⟩
        rw [ringEdgeMem, ringOfDiamonds_inc_iff]; exact .inl rfl
      | midQ =>
        refine ⟨ringEdgeMem k hk i .pq, .inl rfl, ?_⟩
        rw [ringEdgeMem, ringOfDiamonds_inc_iff]; exact .inr rfl
      | tail =>
        refine ⟨ringEdgeMem k hk i .link, .inr rfl, ?_⟩
        rw [ringEdgeMem, ringOfDiamonds_inc_iff]; exact .inl rfl
  · ext ⟨⟨i, re⟩, _⟩
    simp only [M₁, M₂, M₃, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨h1, h2⟩, _⟩
    cases re <;> simp at h1 h2

end BaseGraphs

end Papers.arxiv_2609_28118
